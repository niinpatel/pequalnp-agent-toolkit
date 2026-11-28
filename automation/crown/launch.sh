#!/usr/bin/env bash
# launch.sh: the 3-hour symmetry-broken T2 searches for the crown steps (12 cadical) and the send watcher.
#   m=7 s=15 -> L-meta-18259 (7x7 <= 22); m=6 s=12 or m=8 s=18 -> L-meta-18260 (8x8 <= 26); m=8 s=17 -> L-meta-18830 (8x8 <= 25)
# Stop: python3 killsolvers.py ; then kill the crownwatch.sh process (see ps).
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
cd $PNP_SCRATCH/crown || exit 1
export TMPDIR=$PWD
for a in "6 12 0" "6 12 1" "6 12 2" "7 15 0" "7 15 1" "7 15 2" "7 15 3" "8 17 0" "8 17 1" "8 17 2" "8 18 0" "8 18 1"; do
  set -- $a
  nohup python3 t2syn.py "$1" "$2" 10800 "$3" sb > "run-m$1-s$2-r$3-sb.log" 2>&1 &
done
pgrep -f crownwatch.sh > /dev/null || nohup ./crownwatch.sh 1400 > watch.out 2>&1 &
