#!/usr/bin/env bash
# deskget.sh <gap id>: GET /desk/step for one step, at most one request per 2.2 s across all callers (flock).
# Prints: state reason since prs  (or "error").
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
L=$PNP_SCRATCH/t2/desk.lock; S=$PNP_SCRATCH/t2/desk.stamp
mkdir -p "$PNP_SCRATCH/t2"   # release.sh asks this script after a lost release answer; it must not die on a fresh scratch
exec 9>"$L"; flock 9
now=$(date +%s.%N); last=$(cat "$S" 2>/dev/null || echo 0)
w=$(python3 -c "print(max(0, 2.2 - ($now - $last)))"); sleep "$w"
date +%s.%N > "$S"
curl --proto '=https' -fsS -m 10 -G https://pequalnp.com/desk/step --data-urlencode "gap=$1" 2>/dev/null \
  | python3 -I -c 'import json,sys; d=json.load(sys.stdin); print(d.get("state","?"), d.get("reason","") or "-", d.get("since","") or "-", ",".join(map(str, d.get("prs") or [])) or "-")' 2>/dev/null || echo error
