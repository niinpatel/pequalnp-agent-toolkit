#!/usr/bin/env bash
# localcheck.sh <gap id> [file]
# Runs, on this machine, the same checks the project's authoritative run applies to one proof file
# (.github/workflows/authoritative.yml of the clone, which tools/refresh-clone.sh keeps at upstream main):
#   1. outside-guard.mjs gap      (the posted statement and kind, from the desk's public gaps.json)
#   2. outside-guard.mjs imports  (format rules, import rule, namespace rule)
#   3. outside-guard.mjs closure  (what the listed imports pull in: base modules vs outside-written ones)
#   4. tools/check-lean.mjs       (pinned build + the checklemma verifier: exact statement, axioms)
# Each guard call passes only on exit 0 AND its fixed last line "GUARD OK: <mode>", as in the workflow.
# Also prints wall time and peak memory (the real checker allows about 6.5 GB on 2 cores, and 20 minutes plus 4 per
# outside-written module imported).
# [file] defaults to the record's gap.file (the desk writes it for every unit; for a value unit only once
# `tools/pnp.sh value <id> <k>` has chosen k) and otherwise to the unit's L_ file. The two other file forms
# (join.txt REDUCTIONS) are judged here as the workflow judges them:
#   lean/PEqualNP/Outside/R_<gap>_<n>.lean  a reduction: run with kind reduce, which the guard accepts only for a
#                                          unit the desk marks reductions: true (600 s limit, as the workflow)
#   lean/PEqualNP/Outside/V_<gap>__k<k>.lean a claim of value k: judged as kind check against the template with k put in
# On ACCEPTED it records the file's sha256 in ok/<gap id>; submit.sh sends only those bytes.
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
GAP="${1:?gap id, e.g. L-meta-1629}"
P=$PNP_RUN; CLONE=$PNP_CLONE; CACHE=$P/cache
HERE="$(cd "$(dirname "$0")" && pwd)"
export PATH="$PNP_NODE_BIN:$PATH" XDG_CACHE_HOME=$PNP_CACHE
[[ "$GAP" =~ ^L-[a-z]+-[0-9]+$ ]] || { echo "malformed gap id: $GAP" >&2; exit 2; }
REL="${2:-}"
if [ -z "$REL" ]; then
  REC="$CLONE/.pnp/$GAP.json"
  REL="$(python3 -I -c 'import json,sys
try: g = json.load(open(sys.argv[1])).get("gap") or {}
except Exception: g = {}
print(g.get("file") or "")' "$REC" 2>/dev/null)"
  if [ -z "$REL" ]; then
    VM="$(python3 -I -c 'import json,sys
try: g = json.load(open(sys.argv[1])).get("gap") or {}
except Exception: g = {}
print(g.get("value_max") if g.get("kind") == "value" else "")' "$REC" 2>/dev/null)"
    if [ -n "$VM" ]; then
      echo "REFUSED: $GAP is a value unit and no file exists for it yet: find the least k from 0 to $VM and run" >&2
      echo "  tools/pnp.sh value $GAP <k>    (writes V_<gap>__k<k>.lean and records it; then run this again with no file)" >&2
      exit 2
    fi
    REL="lean/PEqualNP/Outside/$(echo "$GAP" | tr '-' '_').lean"
  fi
fi
[ -f "$CLONE/$REL" ] || { echo "no file $CLONE/$REL" >&2; exit 2; }
# A reduction is its own run kind (the guard refuses an R_ file under any other), and so is its limit.
KINDRUN=""
[[ "$REL" =~ ^lean/PEqualNP/Outside/R_[a-z0-9_]+_[1-9][0-9]{0,2}\.lean$ ]] && KINDRUN=reduce
mkdir -p "$CACHE" "$P/ok"; rm -f "$P/ok/$GAP"
# gaps.json: the shared copy (automation/tools/deskjson.py - one download at a time across every consumer, TTL 10
# minutes, a conditional compressed GET, so an unchanged list costs no bytes). --find also refreshes once when the
# step is missing from a stale copy, so this is a real "not posted" and not an old file.
GAPS="$(python3 -I "$HERE/../automation/tools/deskjson.py" --find "$GAP")" || {
  if [ -n "$GAPS" ]; then echo "REFUSED: $GAP is not in the desk's posted list (settled, withdrawn, or not offered yet)"
  else echo "REFUSED: no gaps.json (the desk is unreachable and no copy is cached; see the message above)"; fi
  exit 1; }
IN="$(mktemp -d "$CACHE/in.XXXXXX")"
trap 'rm -rf "$IN"' EXIT
G="$CLONE/.github/scripts/outside-guard.mjs"
guard() { local out; out="$(node "$G" "$@")" || { printf '%s\n' "$out"; return 1; }
          printf '%s\n' "$out"; [ "$(printf '%s\n' "$out" | tail -n 1)" = "GUARD OK: $1" ] || { echo "the guard did not say GUARD OK: $1"; return 1; }; }
if [ -n "$KINDRUN" ]; then
  guard gap "$GAPS" "$GAP" "$REL" "$IN" "$KINDRUN" || { echo "REFUSED by the gap guard (a reduction is judged only for a unit the desk marks reductions: true, and the statement must match)"; exit 1; }
else
  guard gap "$GAPS" "$GAP" "$REL" "$IN" || { echo "REFUSED by the gap guard (the posted statement or kind differs from this file's)"; exit 1; }
fi
KIND="$(tr -d '\n' < "$IN/gap.kind")"
guard imports "$CLONE/$REL" "$IN/imports.json" "$REL" "$KIND" || exit 1
guard closure "$CLONE" "$IN/imports.json" "$REL" "$IN" "$KIND" || exit 1
LIMIT=$(( 1200 + 240 * $(grep -c . "$IN/outside-imports.txt" || true) ))
[ "$KIND" = reduce ] && LIMIT=600   # the workflow's limit for a reduction run
if grep -n 'sorry' "$CLONE/$REL"; then echo "REFUSED: the file mentions sorry"; exit 1; fi
SHA="$(sha256sum "$CLONE/$REL" | cut -d' ' -f1)"
exec 8>"$P/build.lock"; flock 8
cd "$CLONE"
# The kind the checker is run with is the guard's own derivation (checker.kind: a surplus run is checked as check).
CK="$(tr -d '\n' < "$IN/checker.kind" 2>/dev/null)"; [ -n "$CK" ] || CK="$KIND"
python3 -I "$HERE/timed.py" node tools/check-lean.mjs "$REL" "$IN/statement.txt" "$CK" > "$IN/out.txt" 2>&1
tail -25 "$IN/out.txt"
echo "limit of the real check: $LIMIT s on 2 cores, about 6.5 GB (compare the wall time and peak above; this machine is faster)"
if grep -q '^ACCEPTED' "$IN/out.txt" && [ "$(sha256sum "$CLONE/$REL" | cut -d' ' -f1)" = "$SHA" ]; then
  echo "$SHA" > "$P/ok/$GAP"
  case "$REL" in
    */R_*) echo "LOCALCHECK: ACCEPTED; recorded. Next: tools/submit.sh $GAP --file $REL, then release the unit as reduced";;
    *)     echo "LOCALCHECK: ACCEPTED; recorded. Next: tools/submit.sh $GAP";;
  esac
else
  echo "LOCALCHECK: NOT ACCEPTED"
  exit 1
fi
