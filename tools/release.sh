#!/usr/bin/env bash
# release.sh <gap id> <reason> [sha256]: give a step back to the desk and stop renewing its lease.
# reasons: hypothesis_too_weak | missing_lemma | statement_seems_false | does_not_elaborate | exhausted |
#          out_of_time | other | reduced (after a reduction R_ file was sent for the step)
#
# The id leaves active.txt only when the desk confirms the release. A lease line dropped while the desk still has the
# unit leased is the worst case this script can produce: nothing renews the lease any more, it dies 20 minutes later,
# and the next release or beat then fails with "no such live lease", which looks like the operator's mistake. So:
#   1. the answer is a JSON object without an error: applied. Drop the line, print the answer.
#   2. the answer says the lease is already gone ("no such live lease"): nothing to give back and nothing to renew.
#      Drop the line.
#   3. anything else - a refusal, or an answer that is not JSON at all (Cloudflare error 1101, a 5xx, no answer) -
#      is not enough to act on, because after a 1101 the desk has often applied the release and only the answer was
#      lost. Ask the desk for the step's state (one rate-limited GET /desk/step): state leased = the release was NOT
#      applied, keep the line (the beat loop keeps renewing the lease) and exit 1 with the desk's message; any other
#      state = it was applied, drop the line and say so.
# Exit 0: the lease is gone (the line was dropped). Exit 1: it is still ours (the line was kept). Exit 2: bad input.
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE; HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DG="$PNP_SCRATCH/tools/deskget.sh"; [ -x "$DG" ] || DG="$HERE/../automation/tools/deskget.sh"
id="${1:-}"; reason="${2:-}"; prog="${3:-}"
[ -n "$id" ] && [ -n "$reason" ] || { echo "usage: release.sh <gap id> <reason> [sha256]" >&2; exit 2; }
[[ "$id" =~ ^L-[a-z]+-[0-9]+$ ]] || { echo "malformed gap id" >&2; exit 2; }
[[ "$reason" =~ ^(hypothesis_too_weak|missing_lemma|statement_seems_false|does_not_elaborate|exhausted|out_of_time|other|reduced)$ ]] || { echo "unknown reason" >&2; exit 2; }
# out: for the operator, rec: one line in $PNP_RUN/actions.log (the ledger).
out() { printf '%s\n' "$*"; }
rec() { printf '%s\n' "$(date -u +%FT%TZ) $*" >> "$P/actions.log"; }
drop_line() { [ -f "$P/active.txt" ] || return 0; grep -vx "$id" "$P/active.txt" > "$P/active.tmp"; mv "$P/active.tmp" "$P/active.txt"; }
# A desk answer as data for a terminal: printable ASCII, one line, capped.
flat() { python3 -I -c 'import re,sys; print(re.sub(r"[^ -~]", " ", sys.stdin.read()).strip()[:400])' 2>/dev/null; }
# applied | gone | refused | unclear, from the release answer alone.
verdict() { python3 -I -c 'import json,re,sys
try: d = json.loads(sys.stdin.read().strip())
except Exception: d = None
if not isinstance(d, dict): print("unclear"); raise SystemExit
err = d.get("error") or (None if d.get("ok") is not False else (d.get("say") or "refused"))
if not err: print("applied"); raise SystemExit
print("gone" if re.search(r"no such live lease|no live lease|not leased|lease (has )?expired", str(err), re.I) else "refused")'; }

exec 9>"$P/desk.lock"; flock 9
cd "$CLONE" 2>/dev/null || { echo "release.sh: no clone at $CLONE" >&2; exit 2; }
[ -f ".pnp/$id.json" ] || { echo "release.sh: no lease on $id is recorded here (.pnp/$id.json), so the desk was not called: take it first (tools/pnp.sh next) or check the id" >&2; exit 2; }
ans="$(tools/pnp.sh release "$id" "$reason" ${prog:+"$prog"} 2>&1)"
v="$(printf '%s' "$ans" | verdict)"; case "$v" in applied|gone|refused|unclear) ;; *) v=unclear ;; esac
bare="$(printf '%s' "$ans" | flat)"

if [ "$v" = applied ]; then
  drop_line; rec "RELEASE $id $reason"
  out "released $id ($reason); the desk says: $bare"
  exit 0
fi
if [ "$v" = gone ]; then
  drop_line; rec "RELEASE $id $reason (the lease was already gone)"
  out "$id: the desk says this lease is already gone ($bare), so there was nothing to give back and nothing can"
  out "renew it; the line was dropped from active.txt."
  exit 0
fi

# Not enough to act on: ask the desk what the step's state is now (rate-limited, one GET).
line="$("$DG" "$id" 2>/dev/null | head -1)"
st="$(printf '%s' "$line" | awk '{print $1}')"; case "$st" in ""|error|'?') st="" ;; esac
if [ -n "$st" ] && [ "$st" != leased ]; then
  drop_line; rec "RELEASE $id $reason (confirmed by /desk/step: $st)"
  out "the release call answered '$v': $bare"
  out "but /desk/step now says: $line"
  out "so the release was applied (the lost answer is the Cloudflare 1101 case); $id is gone from active.txt"
  exit 0
fi
if [ "$st" = leased ]; then
  rec "RELEASE-FAILED $id $reason ($v; /desk/step still says leased)"
  out "NOT RELEASED: the desk answered '$v': $bare"
  out "/desk/step still says: $line"
  out "so the release was not applied. The line stays in active.txt and the beat loop keeps renewing the lease;"
  out "fix the reason or retry: $0 $id $reason${prog:+ $prog}"
  exit 1
fi
rec "RELEASE-FAILED $id $reason ($v; /desk/step gave no answer)"
out "NOT CONFIRMED: the desk answered '$v': $bare"
out "/desk/step gave no answer either, so this script cannot tell whether the release was applied. The line stays in"
out "active.txt, so the lease is still renewed. Check the step's state ($DG $id) before retrying: a blind retry of a"
out 'release that did land fails with "no such live lease".'
exit 1
