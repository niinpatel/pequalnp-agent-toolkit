#!/usr/bin/env bash
# checker-selftest.sh: offline smoke test of the local checker (no desk, no GitHub, no model spend), for after a
# reboot, a VM resize or tools/refresh-clone.sh. Uses the merged proof of L-meta-20357 (upstream main, 2026-11-26),
# renamed to L_cal_meta_20357 so it is not the merged file itself, and its posted statement (selftest/).
#   1. positive control: guard imports + closure, then tools/check-lean.mjs with the true statement -> ACCEPTED
#   2. negative control: the same file against the statement with 28 changed to 29 -> REJECTED (statement)
# Prints SELFTEST OK or SELFTEST FAILED. Serialised with every other build (build.lock); about 2 minutes, ~14 GB.
# The renamed file is removed afterwards (its build products stay in lean/.lake, harmlessly).
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
P=$PNP_RUN; CLONE=$PNP_CLONE; HERE="$(cd "$(dirname "$0")" && pwd)"
export PATH="$PNP_NODE_BIN:$PATH" XDG_CACHE_HOME=$PNP_CACHE
cd "$CLONE" || exit 1
SRC=lean/PEqualNP/Outside/L_meta_20357.lean; F=lean/PEqualNP/Outside/L_cal_meta_20357.lean
[ -f "$SRC" ] || { echo "SELFTEST FAILED: $SRC is missing (clone not at upstream main?)"; exit 1; }
[ -e "$F" ] && { echo "SELFTEST FAILED: $F exists already; look at it and remove it first"; exit 1; }
IN="$(mktemp -d "$P/cache/selftest.XXXXXX")"; trap 'rm -rf "$IN"; rm -f "$CLONE/$F"' EXIT
sed 's/L_meta_20357/L_cal_meta_20357/g' "$SRC" > "$F"
cp "$HERE/selftest/L-meta-20357.statement.txt" "$IN/good.txt"; sed 's/) 28$/) 29/' "$IN/good.txt" > "$IN/bad.txt"
cmp -s "$IN/good.txt" "$IN/bad.txt" && { echo "SELFTEST FAILED: could not build the negative statement"; exit 1; }
echo '["PEqualNP.Defs"]' > "$IN/imports.json"
G=.github/scripts/outside-guard.mjs
[ "$(node "$G" imports "$F" "$IN/imports.json" "$F" check | tail -1)" = "GUARD OK: imports" ] || { echo "SELFTEST FAILED: guard imports"; exit 1; }
[ "$(node "$G" closure "$CLONE" "$IN/imports.json" "$F" "$IN" check | tail -1)" = "GUARD OK: closure" ] || { echo "SELFTEST FAILED: guard closure"; exit 1; }
exec 8>"$P/build.lock"; flock 8
python3 -I "$HERE/timed.py" node tools/check-lean.mjs "$F" "$IN/good.txt" check > "$IN/good.out" 2>&1
python3 -I "$HERE/timed.py" node tools/check-lean.mjs "$F" "$IN/bad.txt" check > "$IN/bad.out" 2>&1
grep -E '^(ACCEPTED|REJECTED|TIME)' "$IN/good.out" | cut -c1-160; grep -E '^(ACCEPTED|REJECTED|TIME)' "$IN/bad.out" | cut -c1-160
if grep -q '^ACCEPTED (check)' "$IN/good.out" && grep -q '^REJECTED (statement)' "$IN/bad.out" && ! grep -q '^ACCEPTED' "$IN/bad.out"; then
  echo "SELFTEST OK"
else
  echo "SELFTEST FAILED (outputs kept in $P/cache/selftest-failed)"; rm -rf "$P/cache/selftest-failed"; cp -r "$IN" "$P/cache/selftest-failed"; exit 1
fi
