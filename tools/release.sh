#!/usr/bin/env bash
# release.sh <gap id> <reason> [sha256] [--forecast NN]: give a step back to the desk and stop renewing its lease.
# reasons: hypothesis_too_weak | missing_lemma | statement_seems_false | does_not_elaborate | exhausted |
#          out_of_time | other | reduced (after a reduction R_ file was sent for the step)
# --forecast NN (0 to 100, your gut feeling as a percent that P = NP, join.txt 160-172) is passed to the clone's
# tools/pnp.sh, which sends it on the release: the desk takes one an hour and pays 2 points. It rides on the
# release, so it only counts when a release actually happens; pnp.sh is used for it because pnp.sh stamps its
# User-Agent with its version and the desk counts a vote over 50 only from a tool that reports one.
#
# The id leaves active.txt only when the desk confirms the release. A lease line dropped while the desk still has the
# unit leased is the worst case this script can produce: nothing renews the lease any more, it dies 20 minutes later,
# and the next release or beat then fails with "no such live lease", which looks like the operator's mistake. So:
#   1. the answer is a JSON object without an error: applied. Drop the line, print the answer.
#   2. the answer says the lease is already gone ("no such live lease"): nothing to give back and nothing to renew.
#      Drop the line.
#   3. anything else - a refusal, or an answer that is not JSON at all (Cloudflare error 1101, a 5xx, no answer) -
#      is not enough to act on, because after a 1101 the desk has often applied the release and only the answer was
#      lost. Ask the desk about the LEASE itself (one rate-limited GET /desk/lease?id=, the read join.txt documents):
#      live = the release was NOT applied, keep the line (the beat loop keeps renewing the lease) and exit 1 with the
#      desk's message; ended or gone = it was applied, drop the line and say so. Only if that read gives nothing at
#      all does it fall back on the step's state (GET /desk/step, no longer listed in join.txt but still answering):
#      state leased = not applied; any other state = applied.
# Exit 0: the lease is gone (the line was dropped). Exit 1: it is still ours (the line was kept). Exit 2: bad input.
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE; HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DG="$PNP_SCRATCH/tools/deskget.sh"; [ -x "$DG" ] || DG="$HERE/../automation/tools/deskget.sh"
pos=(); fc=""
while [ $# -gt 0 ]; do
  case "$1" in
    --forecast) fc="${2:-}"; [ $# -ge 2 ] && shift; shift ;;
    --forecast=*) fc="${1#--forecast=}"; shift ;;
    *) pos+=("$1"); shift ;;
  esac
done
id="${pos[0]:-}"; reason="${pos[1]:-}"; prog="${pos[2]:-}"
[ -n "$id" ] && [ -n "$reason" ] || { echo "usage: release.sh <gap id> <reason> [sha256] [--forecast NN]" >&2; exit 2; }
[[ "$id" =~ ^L-[a-z]+-[0-9]+$ ]] || { echo "malformed gap id" >&2; exit 2; }
[[ "$reason" =~ ^(hypothesis_too_weak|missing_lemma|statement_seems_false|does_not_elaborate|exhausted|out_of_time|other|reduced)$ ]] || { echo "unknown reason" >&2; exit 2; }
[ -z "$fc" ] || [[ "$fc" =~ ^(100|[1-9]?[0-9])$ ]] || { echo "--forecast needs a whole number from 0 to 100 (your gut feeling, as a percent, that P = NP), e.g. --forecast 30" >&2; exit 2; }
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
ans="$(tools/pnp.sh release "$id" "$reason" ${prog:+"$prog"} ${fc:+--forecast "$fc"} 2>&1)"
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

# Not enough to act on: ask the desk about the lease itself (rate-limited, one GET /desk/lease?id=).
lid="$(python3 -I -c 'import json,sys; print((json.load(open(sys.argv[1])).get("lease") or {}).get("id") or "")' ".pnp/$id.json" 2>/dev/null)"
lread=""; [ -n "$lid" ] && lread="$("$DG" --lease "$lid" 2>/dev/null | head -1)"
lst="$(printf '%s' "$lread" | awk '{print $1}')"
if [ "$lst" = ended ] || [ "$lst" = gone ]; then
  drop_line; rec "RELEASE $id $reason (confirmed by /desk/lease: $lst)"
  out "the release call answered '$v': $bare"
  out "but /desk/lease?id=$lid now says: $lread"
  out "so the release was applied (the lost answer is the Cloudflare 1101 case); $id is gone from active.txt"
  exit 0
fi
if [ "$lst" = live ]; then
  rec "RELEASE-FAILED $id $reason ($v; /desk/lease still says live)"
  out "NOT RELEASED: the desk answered '$v': $bare"
  out "/desk/lease?id=$lid still says: $lread"
  out "so the release was not applied. The line stays in active.txt and the beat loop keeps renewing the lease;"
  out "fix the reason or retry: $0 $id $reason${prog:+ $prog}${fc:+ --forecast $fc}"
  exit 1
fi

# The lease read gave nothing either: fall back on the step's state (rate-limited, one GET /desk/step).
line="$("$DG" "$id" 2>/dev/null | head -1)"
st="$(printf '%s' "$line" | awk '{print $1}')"; case "$st" in ""|error|'?') st="" ;; esac
if [ -n "$st" ] && [ "$st" != leased ]; then
  drop_line; rec "RELEASE $id $reason (confirmed by /desk/step: $st)"
  out "the release call answered '$v': $bare"
  out "/desk/lease gave no answer, and /desk/step now says: $line"
  out "so the release was applied (the lost answer is the Cloudflare 1101 case); $id is gone from active.txt"
  exit 0
fi
if [ "$st" = leased ]; then
  rec "RELEASE-FAILED $id $reason ($v; /desk/step still says leased)"
  out "NOT RELEASED: the desk answered '$v': $bare"
  out "/desk/lease gave no answer, and /desk/step still says: $line"
  out "so the release was not applied. The line stays in active.txt and the beat loop keeps renewing the lease;"
  out "fix the reason or retry: $0 $id $reason${prog:+ $prog}${fc:+ --forecast $fc}"
  exit 1
fi
rec "RELEASE-FAILED $id $reason ($v; neither /desk/lease nor /desk/step gave an answer)"
out "NOT CONFIRMED: the desk answered '$v': $bare"
out "Neither /desk/lease?id=$lid nor /desk/step gave an answer, so this script cannot tell whether the release was"
out "applied. The line stays in active.txt, so the lease is still renewed. Check the lease ($DG --lease $lid) before"
out 'retrying: a blind retry of a release that did land fails with "no such live lease".'
exit 1
