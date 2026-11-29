#!/usr/bin/env bash
# unit-triage.sh <gap id>: one-screen report on a held unit -- family, statement shape, and the
# cheapest concrete attempt for that family.  Data only: no desk traffic, no clone writes
# (the emitter runs in dry-run mode and writes /tmp).  Checked in from the shift scratch/triage2.sh.
set -uo pipefail
id="${1:?gap id (e.g. L-meta-63792)}"
. "$(dirname "$0")/../automation/tools/pnp_config.sh"
J="$PNP_CLONE/.pnp/$id.json"
[ -f "$J" ] || { echo "no $J (lease the unit first, or the clone was refreshed since)"; exit 1; }

python3 - "$J" <<'PY'
import json, sys, re
g = json.load(open(sys.argv[1])); g = g.get('gap', g)
s = g.get('statement', ''); t = g.get('title', '')
print('id:', g.get('id'), '| weight:', g.get('weight'), '| depth:', g.get('depth'),
      '| pr_open:', g.get('pr_open'), g.get('pr_numbers'))
print('title:', t)
print('imports:', g.get('imports'), '| file:', g.get('file'))
fam = []
if 'one NOT gate' in t:                              fam.append('one-NOT family (existence if "Can one NOT gate shorten", refutation if "saves nothing")')
if 'Represents' in s and s.lstrip().startswith('∃'):  fam.append('EXISTENCE step: emitter route (explicit circuit)')
if 'It is false that' in t:                          fam.append('REFUTATION step: needs a lower bound or an explicit counterexample')
print('family:', '; '.join(fam) if fam else 'UNCLASSIFIED -- read the statement in full')
m = re.search(r'Represents \(fun \(i : Fin (\d+)\) \(j : Fin \d+\) => Nat\.testBit (\d+)', s)
if m:
    n, N = int(m.group(1)), int(m.group(2))
    ones = sum((N >> (n * i + j)) & 1 for i in range(n) for j in range(n))
    b = re.search(r'C\.size ≤ (\d+)', s); rb = re.search(r'ReadsBack (\d+)', s)
    print('side table:', n, 'x', n, '| ones:', ones, '| size bound:', b.group(1) if b else '?',
          '| readback:', rb.group(1) if rb else '?')
PY

route=$(python3 - "$J" <<'PY'
import json, sys, re
g = json.load(open(sys.argv[1])); g = g.get('gap', g)
s = g.get('statement', ''); t = g.get('title', '')
if re.search(r'Represents \(fun \(i : Fin', s):
    print('table')
elif 'one NOT gate' in t:
    print('not')
else:
    print('none')
PY
)

case "$route" in
  not)
    echo "--- set-algebra DP (one-NOT family, 1-4 min, treat a timeout as 'not found')"
    timeout 240 python3 "$PNP_REPO/analysis/one-not-gate-family/nottri.py" "$id" 2>&1 | tail -3
    ;;
  table)
    echo "--- rectangle-cover witness (dry run, writes only /tmp)"
    timeout 240 python3 "$PNP_REPO/analysis/side-five-six-tables/witness.py" "$id" --no-compile --out "/tmp/$id.lean" 2>&1 | tail -3
    echo "    witness inside the bound? re-run without --no-compile/--out, then localcheck.sh, then submit.sh"
    ;;
  *)
    echo "--- no automatic attempt for this shape; read gap.statement in full"
    ;;
esac
