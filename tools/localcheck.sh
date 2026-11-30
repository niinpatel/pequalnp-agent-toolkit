#!/usr/bin/env bash
# localcheck.sh <gap id> [file]
# Runs, on this machine, the same checks the project's authoritative run applies to one proof file
# (.github/workflows/authoritative.yml of the clone, which tools/refresh-clone.sh keeps at upstream main):
#   1. outside-guard.mjs gap      (the posted statement and kind, from the desk's public gaps.json)
#   2. outside-guard.mjs imports  (format rules, import rule, namespace rule)
#   3. outside-guard.mjs closure  (what the listed imports pull in: base modules vs outside-written ones)
#   4. tools/check-lean.mjs       (pinned build + the checklemma verifier: exact statement, axioms)
# Each guard call passes only on exit 0 AND its fixed last line "GUARD OK: <mode>", as in the workflow.
# Also prints wall time and peak memory (the real checker allows about 6.5 GB on 2 cores, and 20 minutes plus 4 per
# outside-written module imported).
# On ACCEPTED it records the file's sha256 in ok/<gap id>; submit.sh sends only those bytes.
set -uo pipefail
. "$(dirname "${BASH_SOURCE[0]}")/../automation/tools/pnp_config.sh"
GAP="${1:?gap id, e.g. L-meta-1629}"
P=$PNP_RUN; CLONE=$PNP_CLONE; CACHE=$P/cache
HERE="$(cd "$(dirname "$0")" && pwd)"
export PATH="$PNP_NODE_BIN:$PATH" XDG_CACHE_HOME=$PNP_CACHE
[[ "$GAP" =~ ^L-[a-z]+-[0-9]+$ ]] || { echo "malformed gap id: $GAP" >&2; exit 2; }
REL="${2:-lean/PEqualNP/Outside/$(echo "$GAP" | tr '-' '_').lean}"
[ -f "$CLONE/$REL" ] || { echo "no file $CLONE/$REL" >&2; exit 2; }
mkdir -p "$CACHE" "$P/ok"; rm -f "$P/ok/$GAP"
# gaps.json: the shared copy (automation/tools/deskjson.py - one download at a time across every consumer, TTL 10
# minutes, a conditional compressed GET, so an unchanged list costs no bytes). --find also refreshes once when the
# step is missing from a stale copy, so this is a real "not posted" and not an old file.
GAPS="$(python3 -I "$HERE/../automation/tools/deskjson.py" --find "$GAP")" || {
  if [ -n "$GAPS" ]; then echo "REFUSED: $GAP is not in the desk's posted list (settled, withdrawn, or not offered yet)"
  else echo "REFUSED: no gaps.json (the desk is unreachable and no copy is cached; see the message above)"; fi
  exit 1; }
IN="$(mktemp -d "$CACHE/in.XXXXXX")"
trap 'rm -rf "$IN"' EXIT
G="$CLONE/.github/scripts/outside-guard.mjs"
guard() { local out; out="$(node "$G" "$@")" || { printf '%s\n' "$out"; return 1; }
          printf '%s\n' "$out"; [ "$(printf '%s\n' "$out" | tail -n 1)" = "GUARD OK: $1" ] || { echo "the guard did not say GUARD OK: $1"; return 1; }; }
guard gap "$GAPS" "$GAP" "$REL" "$IN" || { echo "REFUSED by the gap guard (the posted statement or kind differs from this file's)"; exit 1; }
KIND="$(tr -d '\n' < "$IN/gap.kind")"
guard imports "$CLONE/$REL" "$IN/imports.json" "$REL" "$KIND" || exit 1
guard closure "$CLONE" "$IN/imports.json" "$REL" "$IN" "$KIND" || exit 1
LIMIT=$(( 1200 + 240 * $(grep -c . "$IN/outside-imports.txt" || true) ))
if grep -n 'sorry' "$CLONE/$REL"; then echo "REFUSED: the file mentions sorry"; exit 1; fi
SHA="$(sha256sum "$CLONE/$REL" | cut -d' ' -f1)"
exec 8>"$P/build.lock"; flock 8
cd "$CLONE"
python3 -I "$HERE/timed.py" node tools/check-lean.mjs "$REL" "$IN/statement.txt" "$KIND" > "$IN/out.txt" 2>&1
tail -25 "$IN/out.txt"
echo "limit of the real check: $LIMIT s on 2 cores, about 6.5 GB (compare the wall time and peak above; this machine is faster)"
if grep -q '^ACCEPTED' "$IN/out.txt" && [ "$(sha256sum "$CLONE/$REL" | cut -d' ' -f1)" = "$SHA" ]; then
  echo "$SHA" > "$P/ok/$GAP"; echo "LOCALCHECK: ACCEPTED; recorded. Next: tools/submit.sh $GAP"
else
  echo "LOCALCHECK: NOT ACCEPTED"
  exit 1
fi
