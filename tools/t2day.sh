#!/usr/bin/env bash
# t2day.sh END_HHMM: run the Table 2 scripted pipeline (scratch/tools/t2loop.sh, 2 drivers x 6 jobs) unattended
# until END (UTC), restarting it whenever it stops for lack of open steps. No agent, no tokens.
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
END="${1:-1500}"; T=$PNP_SCRATCH/tools
while [ "$(date -u +%H%M)" -lt "$END" ]; do
  bash "$T/t2loop.sh" "$END" 2 6
  sleep 300
done
