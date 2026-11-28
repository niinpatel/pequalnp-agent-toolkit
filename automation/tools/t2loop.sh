#!/usr/bin/env bash
# t2loop.sh [END_HHMM] [MAXPAR] [JOBS]: until END (UTC, default 2000) run the scanner (t2scan.py --forever ->
# scratch/t2/scan.txt) and start drivers on the targets t2pick.py lists (A: free open steps, t2run.py --send;
# B: steps leased by others for more than 30 min with no PR, t2run.py --send --leased), at most MAXPAR at once
# (default 2), JOBS processes each (default 6), never the same step twice.  Stops early after 30 min without
# any target.  Log: scratch/t2/loop.log ; tried ids: scratch/t2/tried.txt
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
T=$PNP_SCRATCH/tools; D=$PNP_SCRATCH/t2
END="${1:-2000}"; MAXPAR="${2:-2}"; JOBS="${3:-6}"; touch "$D/tried.txt" "$D/scan.txt"
log() { echo "$(date -u +%H:%M:%S) $*" >> "$D/loop.log"; }
log "loop start END=$END MAXPAR=$MAXPAR JOBS=$JOBS"
python3 "$T/t2scan.py" --forever "$END" > "$D/scan.err" 2>&1 &
SCAN=$!
lastwork=$(date +%s)
while [ "$(date -u +%H%M)" -lt "$END" ]; do
  now=$(date +%s)
  picks="$(python3 "$T/t2pick.py" 2>>"$D/scan.err")"
  running=$(pgrep -fc "^python3 $PNP_SCRATCH/tools/t2run.py " || true)
  { [ -n "$picks" ] || [ "$running" -gt 0 ]; } && lastwork=$now
  if [ $((now - lastwork)) -gt 1800 ]; then log "no target for 30 min; stop"; break; fi
  echo "$picks" | while read -r cls id; do
    [ -z "$id" ] && continue
    running=$(pgrep -fc "^python3 $PNP_SCRATCH/tools/t2run.py " || true)
    [ "$running" -ge "$MAXPAR" ] && break
    grep -qx "$id" "$D/tried.txt" && continue
    echo "$id" >> "$D/tried.txt"; log "start $id class $cls"
    extra=""; [ "$cls" = B ] && extra="--leased"
    ( python3 "$T/t2run.py" "$id" -j "$JOBS" --send $extra > "$D/run-$id.out" 2>&1; rc=$?; echo "$(date -u +%H:%M:%S) done $id exit=$rc" >> "$D/loop.log" ) &
    sleep 1
  done
  sleep 10
done
kill $SCAN 2>/dev/null
log "loop end; waiting for running drivers"
wait
log "loop exit"
