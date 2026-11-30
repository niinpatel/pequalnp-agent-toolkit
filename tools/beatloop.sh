#!/usr/bin/env bash
# beatloop.sh [hours|END_UTC]: every 4 minutes, for each step listed in active.txt:
#   1. renew its lease. A refusal (exit 3) is read, not just obeyed (join.txt): "withdrawn" (or settled/proved) means
#      the unit is gone -> write stop/<id> and drop the line; "no such live lease" (expired or released) means the
#      lease had already ended -> stop/<id> and drop the line too, since nothing can renew it; anything else - above
#      all the six-hour cap, "a beat more than six hours after you took the unit is refused, so plan to finish within
#      six hours; if you need longer, keep your work" - keeps the line, writes $P/beat-refused/<id> and warns once,
#      so a long hard unit does not silently lose its lease and stop the work. A later accepted beat clears the marker.
#   2. read the desk's public state of the step (GET /desk/step) and write it to state/<id>
#      (one line: state, PR numbers, time). A change of state is also logged to actions.log, so
#      agents and the main loop see at once when another agent's pull request appears (pr_open).
#   On the project's stop notice (pnp.sh exit 120: a file STOP on upstream main) it writes stop/<id> and $P/STOPPED:
#   stop all work and tell the owner (join.txt).
# Runs for at most [hours] (default 6), or until END_UTC (e.g. 2026-11-28T06:00Z) - the shift's end time, which
#   cannot pass unnoticed the way an hour count can.
# A lease dies 20 minutes after its last renewal, so this loop going away silently is a slow trap: on every exit
#   (the cap, or a signal) it writes $P/beatloop.stopped: the time, why it stopped and the ids still in active.txt.
#   lease.sh warns when that file exists and active.txt still lists a step. Remove a step's line from active.txt
#   when its work ends.
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE; HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p "$P/stop" "$P/state"; touch "$P/active.txt"
arg="${1:-6}"
if [[ "$arg" =~ ^[0-9]+$ ]]; then cap="a ${arg}-hour cap"; end=$(( $(date +%s) + arg * 3600 ))
else
  end="$(date -u -d "$arg" +%s 2>/dev/null)" || { echo "beatloop.sh [hours|END_UTC]: not an hour count or a UTC time (e.g. 2026-11-28T06:00Z): $arg" >&2; exit 2; }
  cap="the end time $arg"
fi
# The marker of a loop that is running: it is written by the exit handler below, so its presence means the last loop
# is gone and nothing is renewing what active.txt lists.
rm -f "$P/beatloop.stopped"
# bash runs a trap only when the foreground command returns, so a plain `sleep 240` would hold a kill back for up to
# four minutes (seen: a TERM waited 240 s for the marker). Waiting on a background sleep lets the trap run at once.
nap() { sleep "$1" & wait $!; }
why="$cap reached"
finish() {
  ids="$(grep -E '^L-[a-z]+-[0-9]+$' "$P/active.txt" 2>/dev/null | sort -u | tr '\n' ' ')"
  line="$(date -u +%FT%TZ) beatloop stopped ($why); active.txt still lists: ${ids:-nothing}"
  printf '%s\n' "$line" > "$P/beatloop.stopped"
  printf '%s\n' "$line" >> "$P/beat.log"
  [ -z "$ids" ] || printf '%s\n' "WARNING ($why): nothing renews $ids any more, and a lease dies 20 minutes after its last renewal. Start $HERE/beatloop.sh again, or release those steps." >&2
}
trap finish EXIT
trap 'why="signal TERM"; exit 143' TERM
trap 'why="signal INT"; exit 130' INT
trap 'why="signal HUP"; exit 129' HUP
echo "$(date -u +%FT%TZ) beat loop started ($cap), pid $$" >> "$P/beat.log"
while [ "$(date +%s)" -lt "$end" ]; do
  for id in $(grep -E '^L-[a-z]+-[0-9]+$' "$P/active.txt" | sort -u); do
    out="$(cd "$CLONE" && tools/pnp.sh beat "$id" 2>&1)"; rc=$?
    echo "$(date -u +%H:%M:%S) $id rc=$rc $out" >> "$P/beat.log"
    if [ $rc -eq 3 ]; then
      # The desk refused to renew. Three answers, three different things to do (see the header):
      #   settled / withdrawn / proved  the unit is gone: the work must stop at once;
      #   no such live lease / expired / released  the lease had already ended: nothing can renew it;
      #   anything else, above all the six-hour cap  the work is NOT lost: keep the line and say it once.
      case "$out" in
        *withdrawn*|*proved*|*settled*|*"stood down"*|*closed*)
          echo "$out" > "$P/stop/$id"; rm -f "$P/beat-refused/$id"
          grep -vx "$id" "$P/active.txt" > "$P/active.tmp"; mv "$P/active.tmp" "$P/active.txt"
          echo "$(date -u +%FT%TZ) BEAT-WITHDRAWN $id $out" >> "$P/actions.log"
          printf '%s\n' "WARNING: $id was settled or withdrawn (the desk refused the beat: $(printf '%s' "$out" | tail -c 200)); $P/stop/$id is written, so the work on it must stop, and its line is out of active.txt." >&2
          ;;
        *"no such live lease"*|*expired*|*released*)
          echo "$out" > "$P/stop/$id"; rm -f "$P/beat-refused/$id"
          grep -vx "$id" "$P/active.txt" > "$P/active.tmp"; mv "$P/active.tmp" "$P/active.txt"
          echo "$(date -u +%FT%TZ) BEAT-EXPIRED $id $out" >> "$P/actions.log"
          printf '%s\n' "WARNING: the lease on $id had already ended ($(printf '%s' "$out" | tail -c 200)), so there is nothing left to renew and the unit is free again: its line is out of active.txt. Take it again (lease.sh --unit $id) if the work is still wanted, or let it go." >&2
          ;;
        *)
          mkdir -p "$P/beat-refused"
          if [ ! -e "$P/beat-refused/$id" ]; then
            printf '%s %s\n' "$(date -u +%FT%TZ)" "$out" > "$P/beat-refused/$id"
            echo "$(date -u +%FT%TZ) BEAT-REFUSED $id $out" >> "$P/actions.log"
            printf '%s\n' "WARNING: the desk refused the beat on $id but not because the unit is gone ($(printf '%s' "$out" | tail -c 200)). join.txt: a beat more than six hours after you took the unit is refused - if you need longer, keep your work. The line stays in active.txt (marker: $P/beat-refused/$id) and this loop keeps trying; open the pull request with a finished proof, or take the unit again once it is free." >&2
          fi
          ;;
      esac
    elif [ $rc -eq 120 ]; then
      # The project's stop notice (a file STOP on upstream main; tools/pnp.sh exits 120): every held step stops
      # at once (stop/<id>), and the operator tells the owner. The lease is not renewed (pnp.sh does not beat).
      echo "$out" > "$P/stop/$id"; echo "$out" > "$P/STOPPED"
      grep -q "STOPPED $id" "$P/actions.log" 2>/dev/null || echo "$(date -u +%FT%TZ) STOPPED $id (project stop notice)" >> "$P/actions.log"
    elif [ $rc -eq 0 ] && [ -e "$P/beat-refused/$id" ]; then
      # A lease that renews again: the refusal above was not final, so drop the marker (one warning per refusal).
      rm -f "$P/beat-refused/$id"
      echo "$(date -u +%FT%TZ) BEAT-OK $id the desk renewed the lease again; beat-refused marker cleared" >> "$P/actions.log"
    fi
    nap 2
    st="$(curl --proto '=https' -fsS -m 10 -G https://pequalnp.com/desk/step --data-urlencode "gap=$id" 2>/dev/null \
      | python3 -I -c 'import json,sys; d=json.load(sys.stdin); print(d.get("state",""), ",".join(map(str, d.get("prs") or [])) or "-")' 2>/dev/null)"
    if [ -n "$st" ]; then
      old="$(cut -d' ' -f1,2 "$P/state/$id" 2>/dev/null)"
      [ "$old" != "$st" ] && echo "$(date -u +%FT%TZ) STATE $id $st" >> "$P/actions.log"
      echo "$st $(date -u +%H:%M:%S)" > "$P/state/$id"
    fi
    nap 2
  done
  nap 240
done
