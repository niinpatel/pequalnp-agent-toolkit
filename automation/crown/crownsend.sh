#!/usr/bin/env bash
# crownsend.sh <gap id> <t2 json>: crownemit.py -> desk state -> copy into the clone -> localcheck.sh ->
# lease.sh --proof-of (up to 6 tries) -> submit.sh.  Owner's policy (2026-11-26 08:10Z): send without asking.
# Each step is sent at most once (marker sent-<id>).  If the lease is refused, the find is parked in pending-<id>
# and crownwatch.sh retries it every 10 minutes.  A step the desk hands us by mistake is released (reason other).
# Log: scratch/crown/send.log; details <id>.out (appended), this attempt's check <id>.check.out
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
id="$1"; js="$2"; P=$PNP_RUN; W=$P/scratch/crown; PT=$PNP_TOOLS
export XDG_CACHE_HOME=$PNP_CACHE TMPDIR=$W
log() { echo "$(date -u +%H:%M:%S) $id $*" >> "$W/send.log"; }
exec 6>"$W/send-$id.lock"; flock -n 6 || exit 0     # one attempt per step at a time
[ -e "$W/sent-$id" ] && { rm -f "$W/pending-$id"; exit 0; }
mod="$(echo "$id" | tr '-' '_')"; rel="lean/PEqualNP/Outside/$mod.lean"
python3 "$W/crownemit.py" "$id" "$js" "$W/$mod.lean" >> "$W/$id.out" 2>&1 || { log "emit refused ($(basename "$js")): $(tail -1 "$W/$id.out")"; exit 1; }
log "emitted from $(basename "$js"): $(tail -1 "$W/$id.out")"
st="$("$P/scratch/tools/deskget.sh" "$id")"; log "desk: $st"
case "$st" in closed*|checked*|withdrawn*) log "settled; stop"; touch "$W/sent-$id"; rm -f "$W/pending-$id"; exit 0;; esac
[ -e "$P/stop/$id" ] && { log "stop file"; rm -f "$W/pending-$id"; exit 0; }
cp "$W/$mod.lean" "$PNP_CLONE/$rel"
"$PT/localcheck.sh" "$id" > "$W/$id.check.out" 2>&1; cat "$W/$id.check.out" >> "$W/$id.out"
if ! grep -q 'LOCALCHECK: ACCEPTED' "$W/$id.check.out"; then log "localcheck NOT accepted"; rm -f "$PNP_CLONE/$rel"; exit 1; fi
log "localcheck ACCEPTED"
exec 7>"$P/scratch/t2/send.lock"; flock 7   # one lease+send at a time across all senders
l=""
for try in 1 2 3 4 5 6; do
  l="$("$PT/lease.sh" --proof-of "$id" 2>&1 | tee -a "$W/$id.out" | tail -1)"; log "lease try $try: $l"
  [ "$l" = "$id" ] && break
  if [[ "$l" =~ ^L-[a-z]+-[0-9]+$ ]]; then log "desk handed $l instead; releasing it"; "$PT/release.sh" "$l" other >> "$W/$id.out" 2>&1; fi
  sleep 120
done
if [ "$l" != "$id" ]; then log "lease refused; parked for retry"; echo "$js" > "$W/pending-$id"; exit 1; fi
s="$("$PT/submit.sh" "$id" 2>&1)"; echo "$s" >> "$W/$id.out"
log "submit: $(echo "$s" | grep -o 'PR: .*' | head -1) $(echo "$s" | grep -E '^STOP' | head -1)"
if echo "$s" | grep -q 'PR: '; then touch "$W/sent-$id"; rm -f "$W/pending-$id"; else echo "$js" > "$W/pending-$id"; fi
