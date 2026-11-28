#!/usr/bin/env bash
# nrun.sh <gap id> <timeout_s>: SAT probe (nprobe.py); on SAT: nemit.py -> copy into the clone -> localcheck.sh ->
# desk state check -> lease.sh --proof-of -> submit.sh (owner's policy: send every locally ACCEPTED proof).
# Log: scratch/nprobe/run.log ; per-step output scratch/nprobe/<id>.out
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
id="$1"; to="$2"; P=$PNP_RUN; T=$P/scratch/tools; W=$P/scratch/nprobe; PT=$PNP_TOOLS
export PYTHONPATH=$PNP_PYLIB XDG_CACHE_HOME=$PNP_CACHE
log() { echo "$(date -u +%H:%M:%S) $id $*" >> "$W/run.log"; }
r="$(python3 "$T/nprobe.py" "$id" "$to" 2>&1)"; log "probe: ${r:0:300}"
case "$r" in *" SAT "*) ;; *) exit 0;; esac
mod="$(echo "$id" | tr '-' '_')"; rel="lean/PEqualNP/Outside/$mod.lean"
python3 "$T/nemit.py" "$W/$id.json" "$W/$mod.lean" >> "$W/$id.out" 2>&1 || { log "emit failed"; exit 1; }
st="$("$T/deskget.sh" "$id")"; log "desk: $st"
case "$st" in closed*|checked*|withdrawn*) log "settled; stop"; exit 0;; esac  # error/unknown: go on (submit.sh re-checks)
cp "$W/$mod.lean" "$PNP_CLONE/$rel"
"$PT/localcheck.sh" "$id" >> "$W/$id.out" 2>&1
if ! grep -q 'LOCALCHECK: ACCEPTED' "$W/$id.out"; then log "localcheck NOT accepted"; rm -f "$PNP_CLONE/$rel"; exit 1; fi
log "localcheck ACCEPTED"
[ -e "$P/stop/$id" ] && { log "stop file"; exit 0; }
exec 7>"$P/scratch/t2/send.lock"; flock 7   # one lease+send at a time (desk allowance), as t2run.py
for try in 1 2 3 4 5 6; do
  l="$("$PT/lease.sh" --proof-of "$id" 2>&1 | tee -a "$W/$id.out" | tail -1)"; log "lease try $try: $l"
  [ "$l" = "$id" ] && break; sleep 120
done
[ "$l" = "$id" ] || { log "lease refused"; exit 1; }
s="$("$PT/submit.sh" "$id" 2>&1)"; echo "$s" >> "$W/$id.out"; log "submit: $(echo "$s" | grep -o 'PR: .*' | head -1) $(echo "$s" | grep -E '^STOP' | head -1)"
