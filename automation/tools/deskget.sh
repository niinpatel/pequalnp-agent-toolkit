#!/usr/bin/env bash
# deskget.sh <gap id>             GET /desk/step for one step (state reason since prs), or "error".
# deskget.sh --lease <lease id>   GET /desk/lease?id= (join.txt's documented read): one of
#                                   live <expires_at>   the lease is still held and renewed
#                                   ended <expires_at>  it ended (released, expired, or the unit settled)
#                                   gone <text>         nothing was ever issued with that id
#                                   error               no answer worth reading
# At most one desk request per 2.2 s across all callers (flock); both reads share the one stamp.
# /desk/step is no longer listed in join.txt (2026-12-03) but still answers; /desk/lease?id= is the
# route join.txt documents, and it is the lease, not the step, that a release answer is settled against.
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
L=$PNP_SCRATCH/t2/desk.lock; S=$PNP_SCRATCH/t2/desk.stamp
mkdir -p "$PNP_SCRATCH/t2"   # release.sh asks this script after a lost release answer; it must not die on a fresh scratch
exec 9>"$L"; flock 9
now=$(date +%s.%N); last=$(cat "$S" 2>/dev/null || echo 0)
w=$(python3 -c "print(max(0, 2.2 - ($now - $last)))"); sleep "$w"
date +%s.%N > "$S"
if [ "${1:-}" = --lease ]; then
  lid="${2:-}"
  [ -n "$lid" ] || { echo 'usage: deskget.sh --lease <lease id>' >&2; exit 2; }
  curl --proto '=https' -sS -m 10 -G https://pequalnp.com/desk/lease --data-urlencode "id=$lid" 2>/dev/null \
    | python3 -I -c 'import json,sys
try: d = json.load(sys.stdin)
except Exception: print("error"); raise SystemExit
if not isinstance(d, dict): print("error"); raise SystemExit
if isinstance(d.get("live"), bool):
    print("live" if d["live"] else "ended", d.get("expires_at") or d.get("ended_at") or "-")
else:
    print("gone", " ".join(str(d.get("error") or "no lease with that id").split())[:90])' 2>/dev/null || echo error
  exit 0
fi
curl --proto '=https' -fsS -m 10 -G https://pequalnp.com/desk/step --data-urlencode "gap=$1" 2>/dev/null \
  | python3 -I -c 'import json,sys; d=json.load(sys.stdin); print(d.get("state","?"), d.get("reason","") or "-", d.get("since","") or "-", ",".join(map(str, d.get("prs") or [])) or "-")' 2>/dev/null || echo error
