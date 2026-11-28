#!/usr/bin/env bash
# release.sh <gap id> <reason> [sha256]: give a step back to the desk and stop renewing its lease.
# reasons: hypothesis_too_weak | missing_lemma | statement_seems_false | does_not_elaborate | exhausted |
#          out_of_time | other | reduced (after a reduction R_ file was sent for the step)
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE
id="${1:?gap id}"; reason="${2:?reason}"
[[ "$id" =~ ^L-[a-z]+-[0-9]+$ ]] || { echo "malformed gap id" >&2; exit 2; }
[[ "$reason" =~ ^(hypothesis_too_weak|missing_lemma|statement_seems_false|does_not_elaborate|exhausted|out_of_time|other|reduced)$ ]] || { echo "unknown reason" >&2; exit 2; }
exec 9>"$P/desk.lock"; flock 9
cd "$CLONE" && tools/pnp.sh release "$id" "$reason" ${3:+"$3"}; echo
grep -vx "$id" "$P/active.txt" > "$P/active.tmp"; mv "$P/active.tmp" "$P/active.txt"
echo "$(date -u +%FT%TZ) RELEASE $id $reason" >> "$P/actions.log"
