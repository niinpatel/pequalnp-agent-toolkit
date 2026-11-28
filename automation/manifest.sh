#!/usr/bin/env bash
# manifest.sh [--check]: write automation/MANIFEST.sha256, the sha256 of every file deploy.sh installs: everything
# under automation/ except MANIFEST.sha256 itself, deploy.sh, manifest.sh and Python caches. Paths are relative
# (./tools/x.py) and the same in the repo and under $PNP_SCRATCH. Run it after changing anything in automation/.
# --check: change nothing; print the difference and exit 1 if the manifest is out of date (deploy.sh runs this).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
gen() {
  find . -type f ! -path ./MANIFEST.sha256 ! -path ./deploy.sh ! -path ./manifest.sh \
       ! -path '*/__pycache__/*' ! -name '*.pyc' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum
}
if [ "${1:-}" = --check ]; then
  if diff <(gen) MANIFEST.sha256 > /dev/null 2>&1; then echo "MANIFEST.sha256 is current"; exit 0; fi
  echo "MANIFEST.sha256 is out of date (run automation/manifest.sh); < actual files, > manifest:" >&2
  diff <(gen) MANIFEST.sha256 >&2 || true
  exit 1
fi
[ $# -eq 0 ] || { echo "usage: manifest.sh [--check]" >&2; exit 2; }
gen > MANIFEST.sha256
echo "MANIFEST.sha256: $(wc -l < MANIFEST.sha256) files"
