#!/usr/bin/env bash
# crownwatch.sh <END HHMM UTC>: every 20 s, hand each new solver find (t2-m<m>-s<s>[-r<seed>].json written by
# t2syn.py) to crownsend.sh for every crown step it could prove (m = n, or m = n - 2 via the 2 x 2 grid);
# crownemit.py refuses finds that do not meet the step's bound.  No tokens.  Log: scratch/crown/send.log
set -u
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
END="${1:?END HHMM}"; W=$PNP_SCRATCH/crown
TARGETS="L-meta-18259:7 L-meta-18830:8 L-meta-18260:8"   # tightest 8x8 bound first
touch "$W/handled.txt"
while [ "$(date -u +%H%M)" \< "$END" ]; do
  for js in "$W"/t2-m*-s*.json; do
    [ -e "$js" ] || continue
    b="$(basename "$js")"; grep -qx "$b" "$W/handled.txt" && continue
    echo "$b" >> "$W/handled.txt"
    m="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["m"])' "$js")"
    echo "$(date -u +%H:%M:%S) find $b (m=$m)" >> "$W/send.log"
    for t in $TARGETS; do
      id="${t%%:*}"; n="${t##*:}"
      if [ "$m" = "$n" ] || [ "$m" = "$((n - 2))" ]; then "$W/crownsend.sh" "$id" "$js" & fi
    done
  done
  for pf in "$W"/pending-*; do     # finds whose lease was refused: retry every 10 minutes
    [ -e "$pf" ] || continue
    [ -n "$(find "$pf" -mmin +10)" ] || continue
    id="${pf##*/pending-}"; touch "$pf"
    echo "$(date -u +%H:%M:%S) $id retry pending find" >> "$W/send.log"
    "$W/crownsend.sh" "$id" "$(cat "$pf")" &
  done
  sleep 20
done
wait
