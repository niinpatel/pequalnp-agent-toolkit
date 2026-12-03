#!/usr/bin/env bash
# submit.sh <gap id> [--dry-run] [--file <path>] [--forecast NN]: send one checked proof file as a pull request
# (join.txt step 6), without touching the main clone's branch. Serialised. Requires that localcheck.sh accepted
# exactly these bytes.
#   --file <path>  send that file instead of the record's gap.file. Needed for the two other file forms the guard
#                  judges (join.txt REDUCTIONS): a reduction lean/PEqualNP/Outside/R_<gap>_<n>.lean (only for a unit
#                  the desk marks reductions: true, and its n must be free on upstream main - the check below -
#                  and in open pull requests) and, for a value unit, the V_<gap>__k<k>.lean that
#                  `tools/pnp.sh value <id> <k>` wrote.
#   --forecast NN  your gut feeling as a percent that P = NP (join.txt 160-172): the desk takes one an hour and pays
#                  2 points. It goes on the release that frees the unit, through the clone's tools/pnp.sh, which
#                  stamps its User-Agent with its version (the desk counts a vote over 50 only from a tool that
#                  reports one). Without it the release is the plain POST below.
#   1. the file's sha256 must match the one localcheck.sh recorded on ACCEPTED
#   2. the step must still be open, its file must not be on upstream main yet, and upstream main holds no STOP notice
#   3. renew the lease; a 410 that says withdrawn stops here
#   4. a throwaway worktree off upstream/main, one commit adding one file, push, pull request, release
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE; UP=open-goat/pequalnp-proofs
: "${PNP_GH_USER:?GitHub handle unknown: set PNP_GH_USER (or give the clone an origin remote on github.com)}"
export XDG_CACHE_HOME=$PNP_CACHE
id="${1:-}"; [ -n "$id" ] || { echo "usage: submit.sh <gap id> [--dry-run] [--file <path>] [--forecast NN]" >&2; exit 2; }
shift
dry=""; wantfile=""; fc=""
while [ $# -gt 0 ]; do
  case "$1" in
    --dry-run) dry=--dry-run; shift ;;
    --file) wantfile="${2:-}"; [ $# -ge 2 ] && shift; shift ;;
    --file=*) wantfile="${1#--file=}"; shift ;;
    --forecast) fc="${2:-}"; [ $# -ge 2 ] && shift; shift ;;
    --forecast=*) fc="${1#--forecast=}"; shift ;;
    *) echo "submit.sh: unknown argument $1 (usage: submit.sh <gap id> [--dry-run] [--file <path>] [--forecast NN])" >&2; exit 2 ;;
  esac
done
[[ "$id" =~ ^L-[a-z]+-[0-9]+$ ]] || { echo "malformed gap id" >&2; exit 2; }
[ -z "$fc" ] || [[ "$fc" =~ ^(100|[1-9]?[0-9])$ ]] || { echo "--forecast needs a whole number from 0 to 100 (your gut feeling, as a percent, that P = NP), e.g. --forecast 30" >&2; exit 2; }
exec 9>"$P/submit.lock"; flock 9
cd "$CLONE"
J=".pnp/$id.json"; [ -f "$J" ] || { echo "no lease record $J" >&2; exit 1; }
if [ -n "$wantfile" ]; then
  file="$wantfile"
else
  file="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["gap"].get("file") or "")' "$J")"
  [ -n "$file" ] || { echo "no file for $id in its record: a value unit has none until you choose k - run tools/pnp.sh value $id <k>, or pass --file <path>" >&2; exit 1; }
fi
lease="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["lease"]["id"])' "$J")"
# The three file forms the guard judges: L_ (a proof or refutation), R_ (a reduction), V_ (a claim of value k).
[[ "$file" =~ ^lean/PEqualNP/Outside/(L_[a-z0-9_]+|R_[a-z0-9_]+_[1-9][0-9]{0,2}|V_[a-z0-9_]+__k(0|[1-9][0-9]{0,3}))\.lean$ ]] || { echo "unexpected file path $file" >&2; exit 1; }
[[ "$lease" =~ ^[A-Za-z0-9-]{1,64}$ ]] || { echo "unexpected lease id" >&2; exit 1; }
[ -f "$file" ] || { echo "no file $file" >&2; exit 1; }
sha="$(sha256sum "$file" | cut -d' ' -f1)"
[ -f "$P/ok/$id" ] && [ "$(cat "$P/ok/$id")" = "$sha" ] || { echo "not submitted: localcheck.sh has not accepted these exact bytes. Run tools/localcheck.sh $id" >&2; exit 1; }
grep -q 'sorry' "$file" && { echo "the file mentions sorry" >&2; exit 1; }
st="$(curl --proto '=https' -fsS -m 10 -G https://pequalnp.com/desk/step --data-urlencode "gap=$id" | python3 -I -c 'import json,sys; print(json.load(sys.stdin).get("state",""))' 2>/dev/null)"
case "$st" in open|leased|"") ;; pr_open) echo "note: another pull request for this step is waiting; sending ours too (the first accepted proof is recorded)";; *) echo "STOP: the step is no longer open (state: $st)"; exit 3;; esac
git fetch -q upstream main || { echo "fetch failed" >&2; exit 1; }
# The project's stop notice (as tools/pnp.sh stop_check): a file STOP at the root of upstream main stops every send.
if git cat-file -e upstream/main:STOP 2>/dev/null; then echo "STOPPED: the project posted a stop notice on upstream main: $(git cat-file blob upstream/main:STOP | head -1 | tr -cd ' -~' | cut -c1-200). Nothing sent; tell the owner."; exit 120; fi
if git cat-file -e "upstream/main:$file" 2>/dev/null; then
  case "$file" in
    */R_*) echo "STOP: $file is on upstream main already: that reduction number is taken. Use the smallest free n for this unit (check open pull requests for it too)";;
    *) echo "STOP: $file is already on upstream main (proved by someone else)";;
  esac
  exit 3
fi
beat="$(curl -sS -m 10 -X POST "https://pequalnp.com/desk/beat?lease=$lease" 2>/dev/null || true)"
if printf '%s' "$beat" | python3 -I -c 'import json,sys; d=json.load(sys.stdin); sys.exit(0 if isinstance(d,dict) and d.get("withdrawn") is True else 1)' 2>/dev/null; then
  echo "STOP: the step was withdrawn: $(printf '%s' "$beat" | tr -cd ' -~' | cut -c1-300)"; exit 3
fi
if [ "$dry" = "--dry-run" ]; then echo "dry run: all checks passed for $id ($file, lease $lease)"; exit 0; fi
W="$P/wt/$id"; rm -rf "$W"; git worktree prune
git branch -D "$id" >/dev/null 2>&1 || true
git worktree add -q -b "$id" "$W" upstream/main || { echo "worktree failed" >&2; exit 1; }
mkdir -p "$W/$(dirname "$file")"; cp "$file" "$W/$file"
(cd "$W" && git add "$file" && git commit -q -m "$id") || { echo "commit failed" >&2; exit 1; }
[ "$(cd "$W" && git diff --name-status upstream/main HEAD)" = "A	$file" ] || { echo "refused: the branch would change more than one new file" >&2; exit 1; }
[ "$(cd "$W" && git show HEAD:"$file" | sha256sum | cut -d' ' -f1)" = "$sha" ] || { echo "committed bytes differ" >&2; exit 1; }
(cd "$W" && git push -q -u origin "$id") || { echo "push failed" >&2; exit 1; }
url="$(gh pr create --repo "$UP" --head "$PNP_GH_USER:$id" --base main --title "$id" --body "Lease: $lease")" || { echo "gh pr create failed" >&2; exit 1; }
echo "PR: $url"
rm -f "$P/ok/$id"   # sent: the clone refresh no longer keeps this file
if [ -n "$fc" ]; then
  # The forecast rides on the release and goes through pnp.sh, which reports its version in its User-Agent.
  tools/pnp.sh release "$id" submitted --forecast "$fc" 2>&1 | head -3
else
  curl -fsS -X POST "https://pequalnp.com/desk/release?lease=$lease&reason=submitted"; echo
fi
git worktree remove --force "$W"
grep -vx "$id" "$P/active.txt" > "$P/active.tmp"; mv "$P/active.tmp" "$P/active.txt"
echo "$(date -u +%FT%TZ) SUBMIT $id $url" >> "$P/actions.log"
