#!/usr/bin/env bash
. "$(dirname "${BASH_SOURCE[0]}")/../tools/pnp_config.sh"
T=$PNP_SCRATCH/tools
{ for id in L-meta-18090 L-meta-18091 L-meta-18092 L-meta-18093 L-meta-18094 L-meta-18095 L-meta-18096 L-meta-18097 L-meta-18098 L-meta-16095 L-meta-16096 L-meta-16097 L-meta-16098 L-meta-16099; do echo "$id 10800"; done
  for id in L-meta-16088 L-meta-16089 L-meta-16090 L-meta-16091 L-meta-16092 L-meta-16093; do echo "$id 1500"; done; } | xargs -P 20 -n 2 "$T/nrun.sh"
echo "$(date -u +%H:%M:%S) ALL DONE" >> $PNP_SCRATCH/nprobe/run.log
