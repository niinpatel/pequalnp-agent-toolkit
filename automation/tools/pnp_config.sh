# pnp_config.sh: the one place that says where things live (sourced by every shell script; pnp_config.py is the
# Python twin and must hold the same defaults). Each value can be overridden by exporting it before the script runs.
# This file sits in automation/tools/ in the repo and in $PNP_SCRATCH/tools/ on the machine (installed there with
# the rest of automation/ by automation/deploy.sh, see AGENTS.md section 10).
_pnp_here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [ -z "${PNP_REPO:-}" ]; then
  if [ -f "$_pnp_here/../../AGENTS.md" ]; then PNP_REPO="$(cd "$_pnp_here/../.." && pwd)"   # sourced from the repo
  else PNP_REPO="$HOME/pequalnp-agent-toolkit"; fi                                                 # sourced from scratch/tools
fi
: "${PNP_DATA:=/mnt/data}"                          # data disk: runtime folder, caches, node, python libs
: "${PNP_RUN:=$PNP_DATA/pequalnp-agent-toolkit}"          # runtime folder: state, logs, locks, scratch (what actually runs)
: "${PNP_CLONE:=$PNP_RUN/pequalnp-proofs}"          # clone of the fork
: "${PNP_SCRATCH:=$PNP_RUN/scratch}"                # running copies of automation/, per-step scratch
: "${PNP_CACHE:=$PNP_DATA/cache}"                   # XDG_CACHE_HOME for lake / Mathlib
: "${PNP_NODE_BIN:=$PNP_DATA/tools/node/bin}"       # node v22 for the project's checker scripts
: "${PNP_PYLIB:=$PNP_DATA/tools/pylib}"             # python-sat (pip --target)
: "${PNP_LEAN_BIN:=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin}"
: "${PNP_CADICAL:=$PNP_LEAN_BIN/cadical}"           # cadical 2.1.2 (LRAT), ships with the Lean toolchain
PNP_TOOLS="$PNP_REPO/tools"                         # this repo's tools/ (lease, localcheck, submit, release)
# GitHub handle that owns the fork: default = the owner in the clone's origin URL (git@github.com:<user>/<repo>.git)
: "${PNP_GH_USER:=$(git -C "$PNP_CLONE" remote get-url origin 2>/dev/null | sed -nE 's#^(git@github\.com:|https://github\.com/)([^/]+)/.*#\2#p')}"
export PNP_REPO PNP_DATA PNP_RUN PNP_CLONE PNP_SCRATCH PNP_CACHE PNP_NODE_BIN PNP_PYLIB PNP_LEAN_BIN PNP_CADICAL PNP_TOOLS PNP_GH_USER
unset _pnp_here
