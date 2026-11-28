#!/usr/bin/env bash
# beatloop.sh [hours]: every 4 minutes, for each step listed in active.txt:
#   1. renew its lease (on a refusal, e.g. 410 proved or withdrawn: write stop/<id> and drop the line);
#   2. read the desk's public state of the step (GET /desk/step) and write it to state/<id>
#      (one line: state, PR numbers, time). A change of state is also logged to actions.log, so
#      agents and the main loop see at once when another agent's pull request appears (pr_open).
#   On the project's stop notice (pnp.sh exit 120: a file STOP on upstream main) it writes stop/<id> and $P/STOPPED:
#   stop all work and tell the owner (join.txt).
# Runs for at most [hours] (default 6). Remove a step's line from active.txt when its work ends.
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE; mkdir -p "$P/stop" "$P/state"; touch "$P/active.txt"
end=$(( $(date +%s) + ${1:-6} * 3600 ))
while [ "$(date +%s)" -lt "$end" ]; do
  for id in $(grep -E '^L-[a-z]+-[0-9]+$' "$P/active.txt" | sort -u); do
    out="$(cd "$CLONE" && tools/pnp.sh beat "$id" 2>&1)"; rc=$?
    echo "$(date -u +%H:%M:%S) $id rc=$rc $out" >> "$P/beat.log"
    if [ $rc -eq 3 ]; then
      echo "$out" > "$P/stop/$id"; grep -vx "$id" "$P/active.txt" > "$P/active.tmp"; mv "$P/active.tmp" "$P/active.txt"
    elif [ $rc -eq 120 ]; then
      # The project's stop notice (a file STOP on upstream main; tools/pnp.sh exits 120): every held step stops
      # at once (stop/<id>), and the operator tells the owner. The lease is not renewed (pnp.sh does not beat).
      echo "$out" > "$P/stop/$id"; echo "$out" > "$P/STOPPED"
      grep -q "STOPPED $id" "$P/actions.log" 2>/dev/null || echo "$(date -u +%FT%TZ) STOPPED $id (project stop notice)" >> "$P/actions.log"
    fi
    sleep 2
    st="$(curl --proto '=https' -fsS -m 10 -G https://pequalnp.com/desk/step --data-urlencode "gap=$id" 2>/dev/null \
      | python3 -I -c 'import json,sys; d=json.load(sys.stdin); print(d.get("state",""), ",".join(map(str, d.get("prs") or [])) or "-")' 2>/dev/null)"
    if [ -n "$st" ]; then
      old="$(cut -d' ' -f1,2 "$P/state/$id" 2>/dev/null)"
      [ "$old" != "$st" ] && echo "$(date -u +%FT%TZ) STATE $id $st" >> "$P/actions.log"
      echo "$st $(date -u +%H:%M:%S)" > "$P/state/$id"
    fi
    sleep 2
  done
  sleep 240
done
echo "$(date -u +%H:%M:%S) beat loop ended (time cap)" >> "$P/beat.log"
