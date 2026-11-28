#!/usr/bin/env bash
# deskpoll.sh END_UTC [interval_s] [lease.sh options...]: ask the desk for a unit every interval (default 1800 s)
# until END_UTC (e.g. 2026-11-28T03:30Z), with tools/lease.sh (which refreshes the clone first when nothing is held).
# Zero model tokens. Gentle: one desk request per try; waits max(interval, the desk's retry_after_s) between tries.
#   - On a lease (lease.sh exit 0, or 3 = leased but its imports failed to build): starts beatloop.sh if it is not
#     running (so the lease survives until someone works it), prints the lease output, exits 0.
#   - On the project's stop notice (lease.sh prints STOPPED): exits 2.
#   - On 2 refresh failures in a row (e.g. upstream changed the toolchain; the operator must act): exits 4.
#   - At END_UTC with nothing leased: exits 1.
# DESKPOLL_SKIP=<ERE>: a leased unit whose UNIT line matches is released (reason other) at once, then wait 60 s.
# DESKPOLL_ONLY=<ERE>: likewise for a leased unit whose UNIT line does NOT match.
# Stop it: kill its pid, or `touch $PNP_RUN/deskpoll.STOP` (checked before each try).
# Log: $PNP_RUN/logs/deskpoll.log (one line per try).
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; HERE="$(cd "$(dirname "$0")" && pwd)"; L="$P/logs/deskpoll.log"
end="$(date -u -d "${1:?END_UTC, e.g. 2026-11-28T03:30Z}" +%s)" || exit 2; iv="${2:-1800}"; shift; [ $# -gt 0 ] && shift
rm -f "$P/deskpoll.STOP"; fails=0
echo "$(date -u +%FT%TZ) deskpoll start: every ${iv}s until $(date -u -d @"$end" +%FT%TZ), pid $$, options: $*" >> "$L"
while [ "$(date +%s)" -lt "$end" ]; do
  [ -f "$P/deskpoll.STOP" ] && { echo "$(date -u +%FT%TZ) deskpoll: STOP file, ending" >> "$L"; exit 1; }
  out="$("$HERE/lease.sh" "$@" 2>&1)"; rc=$?; last="$(printf '%s\n' "$out" | tail -1)"
  note="$(printf '%s\n' "$out" | grep -E '^(No unit|not leased|no unit)' | head -1 | cut -c1-120)"
  echo "$(date -u +%FT%TZ) rc=$rc last=$last ${note}" >> "$L"
  if printf '%s\n' "$out" | grep -q '^STOPPED'; then printf '%s\n' "$out"; exit 2; fi
  title="$(printf '%s\n' "$out" | grep '^UNIT ' | head -1 | cut -c1-200)"
  if { [ $rc -eq 0 ] || [ $rc -eq 3 ]; } && \
     { { [ -n "${DESKPOLL_SKIP:-}" ] && printf '%s\n' "$title" | grep -qE "$DESKPOLL_SKIP"; } || \
       { [ -n "${DESKPOLL_ONLY:-}" ] && ! printf '%s\n' "$title" | grep -qE "$DESKPOLL_ONLY"; }; }; then
    "$HERE/release.sh" "$last" other > /dev/null 2>&1
    echo "$(date -u +%FT%TZ) SKIPPED $last (released other): $title" >> "$L"; sleep 60; continue
  fi
  if [ $rc -eq 0 ] || [ $rc -eq 3 ]; then
    ps -eo pid,args | grep -qE '^ *[0-9]+ bash [^ ]*beatloop.sh' || \
      nohup setsid "$HERE/beatloop.sh" 6 > /dev/null 2>&1 < /dev/null &
    echo "$(date -u +%FT%TZ) LEASED $last (rc=$rc); beatloop running" >> "$L"
    printf '%s\n' "$out" | tail -40; echo "LEASED $last rc=$rc"; exit 0
  fi
  if printf '%s\n' "$out" | grep -q 'could not be brought up to upstream main'; then
    fails=$((fails+1)); [ $fails -ge 2 ] && { printf '%s\n' "$out" | tail -15; echo "REFRESH FAILED twice"; exit 4; }
  else fails=0; fi
  # Honour the desk's retry_after_s when it names one (never ask sooner than it says), else the interval.
  ra="$(python3 -I -c 'import json,sys; v=json.load(open(sys.argv[1])).get("retry_after_s"); print(v if isinstance(v,int) and 0<v<=3600 else 0)' "$PNP_CLONE/.pnp/.last.json" 2>/dev/null || echo 0)"
  w="$iv"; [ "${ra:-0}" -gt "$w" ] && w="$ra"
  sleep "$w"
done
echo "$(date -u +%FT%TZ) deskpoll: end time reached, nothing leased" >> "$L"; echo "no unit until the end time"; exit 1
