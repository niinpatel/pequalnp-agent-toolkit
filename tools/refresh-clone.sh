#!/usr/bin/env bash
# refresh-clone.sh: bring the clone's main up to upstream main (fast-forward only), so that the desk client
# (tools/pnp.sh), the checker (tools/check-lean.mjs, .github/scripts/outside-guard.mjs), the definitions, the
# library and the merged proofs are the ones the authoritative run uses. Then warm-build the definitions root
# and the checker's verifier.
#   - Serialised with lease.sh/release.sh (desk.lock), submit.sh (submit.lock) and every build (build.lock).
#   - Refuses (exit 1, nothing changed) when: the clone is not on main, a tracked file is modified, the fetch fails,
#     upstream is not a fast-forward of HEAD, or upstream changed the Lean toolchain or the Mathlib pin
#     (lean/lean-toolchain, lean/lake-manifest.json, lean/lakefile.toml): those need `lake exe cache get`
#     (tools/pnp.sh setup), which is the operator's call, not this script's.
#   - Untracked step files under lean/PEqualNP/Outside/ are moved to $P/clone-untracked/<UTC stamp>/ (an old
#     skeleton would otherwise be reused silently by the next lease, and a file that is now on upstream blocks
#     the fast-forward), EXCEPT the files of steps listed in active.txt and files whose current bytes localcheck.sh
#     accepted (ok/<id>, waiting for submit.sh; submit.sh removes ok/<id> once the PR is open). A HELD step's file
#     that is now on upstream main stops the refresh (that step was proved by someone else; settle it first); an
#     accepted-but-unheld file that is now upstream is moved like any other (it can no longer be sent).
#   - Safe to run any time no worker is compiling; lease.sh runs it by itself only when active.txt is empty.
# Exit 0: up to date (or refreshed). Log: $P/logs/refresh-<stamp>.log; actions.log gets a REFRESH line.
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE
export XDG_CACHE_HOME=$PNP_CACHE
exec 9>"$P/desk.lock"; flock 9
exec 7>"$P/submit.lock"; flock 7
exec 8>"$P/build.lock"; flock 8
cd "$CLONE" || exit 1
stamp="$(date -u +%Y%m%dT%H%M%SZ)"
[ "$(git branch --show-current)" = main ] || { echo "refresh: the clone is not on main; nothing changed" >&2; exit 1; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "refresh: tracked files are modified in the clone; nothing changed:" >&2; git status --short --untracked-files=no >&2; exit 1; }
# The fetch is the only step whose time depends on how far behind the clone is: a clone a few days old can be
# thousands of commits behind, and a fixed 180 s converted that into "nothing changed" on every lease until
# someone noticed. PNP_FETCH_TIMEOUT is the budget; a routine catch-up still finishes in seconds.
# A large catch-up is silent, not stalled: GitHub builds the pack on its side before streaming it, so the client
# sees keepalives only (GIT_TRACE_PACKET=1 shows `fetch< ACK`, `fetch< ready`, `fetch< packfile`, then one empty
# channel-1 message every 5 s) and .git/objects/pack gains no tmp_pack. Measured 2026-12-03: a 3-day,
# 25,970-commit gap stayed silent ~12 min, then delivered a 586 MB packfile and fast-forwarded 41,458 files
# (~16 min in all). Killing the fetch discards the server's work and starts it over - three killed attempts
# burned ~17 min and fetched nothing - so for a clone that is days behind raise the budget and wait.
timeout "${PNP_FETCH_TIMEOUT:-900}" git fetch -q upstream main || {
  echo "refresh: git fetch upstream main failed (budget ${PNP_FETCH_TIMEOUT:-900}s; raise PNP_FETCH_TIMEOUT if the clone is far behind); nothing changed" >&2; exit 1; }
old="$(git rev-parse HEAD)"; new="$(git rev-parse upstream/main)"
if [ "$old" = "$new" ]; then echo "refresh: the clone is up to date (${old:0:9})"; exit 0; fi
git merge-base --is-ancestor HEAD upstream/main || { echo "refresh: upstream main is not a fast-forward of the clone's HEAD; nothing changed" >&2; exit 1; }
if ! git diff --quiet HEAD upstream/main -- lean/lean-toolchain lean/lake-manifest.json lean/lakefile.toml lean/lakefile.lean; then
  echo "refresh: upstream changed the Lean toolchain or the Mathlib pin; nothing changed. Needs the operator:" >&2
  git diff --stat HEAD upstream/main -- lean/lean-toolchain lean/lake-manifest.json lean/lakefile.toml lean/lakefile.lean >&2
  echo "  then: git merge --ff-only upstream/main; tools/pnp.sh setup (lake exe cache get)" >&2; exit 1
fi
# Files of steps still held (active.txt) stay; a held step's file that is now on upstream stops the refresh.
keep=" "; for id in $(grep -E '^L-[a-z]+-[0-9]+$' "$P/active.txt" 2>/dev/null | sort -u); do
  f="lean/PEqualNP/Outside/$(echo "$id" | tr '-' '_').lean"
  if [ -e "$f" ] && ! git ls-files --error-unmatch "$f" >/dev/null 2>&1 && git cat-file -e "upstream/main:$f" 2>/dev/null; then
    echo "refresh: $f of the held step $id is now on upstream main (proved by someone else); settle $id first. Nothing changed." >&2; exit 1
  fi
  keep="$keep$f "
done
# Files accepted by localcheck and not yet sent (ok/<id> = their sha256) stay too, unless they are now upstream.
for o in "$P"/ok/L-*; do
  [ -f "$o" ] || continue; id="$(basename "$o")"; f="lean/PEqualNP/Outside/$(echo "$id" | tr '-' '_').lean"
  [ -f "$f" ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "$(cat "$o")" ] && ! git ls-files --error-unmatch "$f" >/dev/null 2>&1 \
    && ! git cat-file -e "upstream/main:$f" 2>/dev/null && keep="$keep$f "
done
moved=0; B="$P/clone-untracked/$stamp"
while IFS= read -r f; do
  [ -n "$f" ] || continue
  case "$keep" in *" $f "*) continue;; esac
  mkdir -p "$B"; mv "$f" "$B/" && moved=$((moved+1))
done < <(git ls-files --others --exclude-standard -- lean/PEqualNP/Outside)
[ "$moved" -eq 0 ] || echo "refresh: moved $moved untracked step files to $B"
behind="$(git rev-list --count HEAD..upstream/main)"
git merge --ff-only -q --no-progress upstream/main || { echo "refresh: the fast-forward failed (an untracked file outside Outside/ in the way?); the moved files are in $B" >&2; exit 1; }
echo "refresh: ${old:0:9} -> ${new:0:9} ($behind commits)"
echo "$(date -u +%FT%TZ) REFRESH ${old:0:9} -> ${new:0:9} ($behind commits, $moved files moved)" >> "$P/actions.log"
mkdir -p "$P/logs"; L="$P/logs/refresh-$stamp.log"
echo "refresh: building PEqualNP.Defs and checklemma (log $L)"
if (cd lean && timeout 3600 lake build PEqualNP.Defs checklemma) > "$L" 2>&1; then
  echo "refresh: build OK ($(grep -c 'Built' "$L") modules built)"
else
  echo "refresh: WARNING: the build of PEqualNP.Defs/checklemma failed; see $L" >&2; tail -5 "$L" >&2; exit 1
fi
