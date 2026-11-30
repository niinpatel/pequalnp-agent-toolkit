#!/usr/bin/env bash
# deploy.sh [--dry-run] [--force]: install this repo's automation/ scripts into $PNP_SCRATCH, where they run.
# The repo is the source: edit here, run automation/manifest.sh, commit, then deploy.
#   1. Refuses if MANIFEST.sha256 does not match the files in automation/ (run manifest.sh first).
#   2. Copies every file listed in the manifest to the same path under $PNP_SCRATCH, keeping its mode. Never
#      deletes anything there: job outputs, logs and results live next to the scripts.
#   3. A scratch file that differs both from the repo and from what the last deploy installed (recorded in
#      $PNP_SCRATCH/.deployed.sha256) was edited in place. Such files are listed and nothing is copied, unless
#      --force. To keep the edit, bring it into the repo first: diff automation/<path> $PNP_SCRATCH/<path>.
#      With no record yet (first deploy onto an existing scratch), every differing file counts as edited.
#   4. Verifies every installed file against the manifest and records it in $PNP_SCRATCH/.deployed.sha256.
# --dry-run prints what would change and copies nothing. Exit 0 = deployed (or nothing to do), 1 = refused.
# Stop running jobs first (AGENTS.md section 8): a script replaced under a running job may misbehave.
set -euo pipefail
A="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
. "$A/tools/pnp_config.sh"
dry=0; force=0
for a in "$@"; do
  case "$a" in --dry-run) dry=1 ;; --force) force=1 ;; *) echo "usage: deploy.sh [--dry-run] [--force]" >&2; exit 2 ;; esac
done
S=$PNP_SCRATCH; M="$A/MANIFEST.sha256"; REC="$S/.deployed.sha256"

if ! out="$("$A/manifest.sh" --check 2>&1)"; then echo "$out" >&2; echo "deploy refused: stale manifest" >&2; exit 1; fi

declare -A last=()
if [ -f "$REC" ]; then while read -r h p; do last[$p]=$h; done < "$REC"; fi

add=(); upd=(); edited=(); same=0
while read -r h p; do
  t="$S/${p#./}"
  if [ ! -e "$t" ]; then add+=("$p"); continue; fi
  th="$(sha256sum "$t" | cut -d' ' -f1)"
  if [ "$th" = "$h" ]; then same=$((same + 1))
  elif [ "${last[$p]:-}" = "$th" ]; then upd+=("$p")
  else edited+=("$p"); fi
done < "$M"

echo "deploy $A -> $S: ${#add[@]} new, ${#upd[@]} updated, ${#edited[@]} edited in scratch, $same unchanged"
for p in ${add[@]+"${add[@]}"}; do echo "  new      $p"; done
for p in ${upd[@]+"${upd[@]}"}; do echo "  update   $p"; done
for p in ${edited[@]+"${edited[@]}"}; do echo "  EDITED   $p   (diff $A/${p#./} $S/${p#./})"; done
if [ ${#edited[@]} -gt 0 ] && [ $force = 0 ]; then
  echo "deploy refused: the EDITED files were changed in scratch since the last deploy; bring the changes into" >&2
  echo "the repo, or rerun with --force to overwrite them" >&2
  exit 1
fi
[ $dry = 1 ] && { echo "dry run: nothing copied"; exit 0; }

for p in ${add[@]+"${add[@]}"} ${upd[@]+"${upd[@]}"} ${edited[@]+"${edited[@]}"}; do
  mkdir -p "$S/$(dirname "${p#./}")"
  cp -p "$A/${p#./}" "$S/${p#./}"
done
(cd "$S" && sha256sum -c --quiet --strict "$M") || { echo "deploy FAILED: verification against the manifest" >&2; exit 1; }
cp "$M" "$REC"
echo "deployed and verified: $(wc -l < "$M") files"
if [ "$PNP_REPO" != "$HOME/pequalnp-agent-toolkit" ]; then
  echo "note: this repo is not at ~/pequalnp-agent-toolkit; export PNP_REPO=$PNP_REPO for the jobs run from $S" >&2
fi
