#!/usr/bin/env bash
# lease.sh [pnp.sh next options]: take one step from the desk (serialised), build the project modules it
# imports, list it for the beat loop, and print the gap id on the last line (or NONE).
#   options are tools/pnp.sh next's: --level <warmup|solid|hard|open>, --kind <prove|refute|search|cut|value>,
#   --another, --hard, --proof-of <id>, --unit <id>. The desk can hand a VALUE unit whatever the ask (pnp.sh asks
#   with &value=1): it has no file until `tools/pnp.sh value <id> <k>` chooses k, and this script says so.
#   Before a fresh lease with no other lease in active.txt, it brings the clone up to upstream main
#   (tools/refresh-clone.sh), so the step's imports, the desk client and the checker are current; if that
#   fails it leases nothing (set LEASE_NO_REFRESH=1 to skip the refresh on purpose).
#   PNP_MODEL (the model doing the work, self-reported to the desk) defaults to claude-opus-5-5.
# Exit 0: leased (id on the last line). Exit 1: nothing leased (last line NONE).
# Exit 3: leased, but building its imports failed: the id is still on the last line, so the caller can release
#   it (does_not_elaborate only if the statement itself fails against upstream main; else other).
# With --proof-of (a proof that localcheck.sh already accepted, which built everything it needs) there is no
# refresh and no imports build.
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE; HERE="$(cd "$(dirname "$0")" && pwd)"
export XDG_CACHE_HOME=$PNP_CACHE PNP_MODEL="${PNP_MODEL:-claude-opus-5-5}"
# A lease dies 20 minutes after its last renewal, and the renewal loop (beatloop.sh) can go away without anyone
# noticing: its hour cap, a kill, a reboot. So before asking for more work, say it if nothing is renewing what
# active.txt already lists (the marker beatloop.sh writes on exit says when and why it stopped last time).
held="$(grep -E '^L-[a-z]+-[0-9]+$' "$P/active.txt" 2>/dev/null | sort -u | tr '\n' ' ')"
# The pattern matches only a beatloop process ('bash <path>beatloop.sh'), never this grep or the operator's shell.
if [ -n "$held" ] && ! ps -eo args= | awk '$1 ~ /(^|\/)bash$/ && $2 ~ /beatloop\.sh$/ {f=1} END{exit !f}'; then
  echo "WARNING: nothing is renewing the leases active.txt still lists ($held); a lease dies 20 minutes after its" >&2
  echo "last renewal. Last stop: $(cat "$P/beatloop.stopped" 2>/dev/null || echo 'no marker (killed hard, or never started)')" >&2
  echo "Start it again: nohup setsid $HERE/beatloop.sh <hours|END_UTC> > /dev/null 2>&1 < /dev/null &" >&2
  echo "$(date -u +%FT%TZ) LAPSE beatloop not running; active.txt lists $held" >> "$P/actions.log"
fi
proof=0; for a in "$@"; do [ "$a" = --proof-of ] && proof=1; done
if [ "$proof" = 0 ] && [ -z "${LEASE_NO_REFRESH:-}" ]; then
  if grep -qE '^L-[a-z]+-[0-9]+$' "$P/active.txt" 2>/dev/null; then
    echo "note: other leases are active, so the clone was not refreshed (run $HERE/refresh-clone.sh between steps)"
  else
    "$HERE/refresh-clone.sh" || { echo "the clone could not be brought up to upstream main; nothing leased"; echo NONE; exit 1; }
  fi
fi
exec 9>"$P/desk.lock"; flock 9
cd "$CLONE"
out="$(tools/pnp.sh next "$@" 2>&1)"; rc=$?
echo "$out" | cut -c1-4000
[ $rc -eq 120 ] && echo "STOPPED: the project posted a stop notice (STOP on upstream main); stop all work and tell the owner"
id="$(python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); g=d.get("gap") or {}; print(g.get("id") or "")' .pnp/.last.json 2>/dev/null)"
if [ $rc -ne 0 ] || [ -z "$id" ] || [ ! -f ".pnp/$id.json" ]; then echo NONE; exit 1; fi
echo "$id" >> "$P/active.txt"
# The desk prices the unit when it leases it (lease.terms: kind, level, points) and counts the lease against a
# capacity it also sends. Nothing read the terms, so level choice was eyeballed and actions.log could not be priced
# afterwards: one line here and in the LEASE line, so points per kind and level come out of the log without opening
# the record.
terms="$(python3 -I -c 'import json,sys
t=((json.load(open(sys.argv[1])).get("lease") or {}).get("terms") or {})
print(" ".join(str(t.get(k, "-")) for k in ("kind", "level", "points")))' ".pnp/$id.json" 2>/dev/null)"
[ -n "${terms:-}" ] || terms="? ? ?"
echo "LEASE PRICE: $id $terms"
echo "$(date -u +%FT%TZ) LEASE $id $* | $terms" >> "$P/actions.log"
# A VALUE unit is the one kind whose file is not written when it is leased (join.txt Kinds): its statement is the
# desk's template with @@VALUE@@ replaced by a k you choose, and tools/pnp.sh value <id> <k> writes the file. Say so
# here, because the skeleton a worker expects is missing.
vfig="$(python3 -I -c 'import json,sys
g=(json.load(open(sys.argv[1])).get("gap") or {})
print(" ".join([str(g.get("value_max")), str(g.get("value_holes"))]) if g.get("kind") == "value" and not g.get("file") else "")' ".pnp/$id.json" 2>/dev/null)"
if [ -n "${vfig:-}" ]; then
  echo "VALUE UNIT: no file yet (least k from 0 to $(echo "$vfig" | cut -d' ' -f1), $(echo "$vfig" | cut -d' ' -f2) hole(s) in the template)."
  echo "  unit-triage.sh $id prints the template; then: tools/pnp.sh value $id <k>, localcheck.sh $id, submit.sh $id"
fi
# Build the project modules the step may import (serialised with every other build here).
mods="$(python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); print(" ".join(m for m in d["gap"].get("imports") or [] if m.startswith("PEqualNP")))' ".pnp/$id.json")"
if [ "$proof" = 0 ] && [ -n "$mods" ]; then
  exec 8>"$P/build.lock"; flock 8
  if ! (cd lean && lake build $mods > "$P/logs/build-imports-$id.log" 2>&1); then
    echo "IMPORTS BUILD FAILED for $id ($mods); see $P/logs/build-imports-$id.log:"
    grep -E '^error' "$P/logs/build-imports-$id.log" | head -5
    echo "$(date -u +%FT%TZ) IMPORTS-FAILED $id" >> "$P/actions.log"
    echo "$id"; exit 3
  fi
fi
echo "$id"
