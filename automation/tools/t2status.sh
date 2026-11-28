#!/usr/bin/env bash
# t2status.sh: one line per step the loop tried: outcome (PR url / skip / failure) from scratch/t2/<id>/log.txt
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
D=$PNP_SCRATCH/t2
for id in $(cat $D/tried.txt); do
  f=$D/$id/log.txt; [ -f "$f" ] || { echo "$id (no log)"; continue; }
  pr=$(grep -o "PR: https[^ ]*" "$f" | head -1)
  m=$(grep -o "AND/OR size [0-9]*" "$f" | head -1)
  t0=$(head -1 "$f" | cut -c2-9); t1=$(tail -1 "$f" | cut -c2-9)
  last=$(tail -1 "$f" | cut -c1-160)
  echo "$id ${m:-?} ${pr:-$last} [$t0-$t1]"
done
