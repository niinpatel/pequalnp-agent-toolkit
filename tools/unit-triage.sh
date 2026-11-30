#!/usr/bin/env bash
# unit-triage.sh [--brief] <gap id>: one-screen report on a held unit -- the price the desk charged, family,
# statement shape, and the cheapest concrete attempt for that family.  Data only: no desk traffic, no clone writes
# (the emitter runs in dry-run mode and writes /tmp).  Checked in from the shift scratch/triage2.sh.
# --brief prints only the id, its price, the file and the statement's shape (a few lines): the desk record
#   .pnp/<id>.json is 3-4k tokens when catted, so read fields from here instead of opening it.
set -uo pipefail
brief=0; id=""
for a in "$@"; do
  case "$a" in
    --brief|-b) brief=1 ;;
    *) [ -n "$id" ] && { echo "usage: unit-triage.sh [--brief] <gap id>" >&2; exit 2; }; id="$a" ;;
  esac
done
[ -n "$id" ] || { echo "usage: unit-triage.sh [--brief] <gap id> (e.g. L-meta-63792)" >&2; exit 2; }
. "$(dirname "$0")/../automation/tools/pnp_config.sh"
J="$PNP_CLONE/.pnp/$id.json"
[ -f "$J" ] || { echo "no $J (lease the unit first, or the clone was refreshed since)"; exit 1; }

python3 - "$J" "$brief" <<'PY'
import json, sys, re
d = json.load(open(sys.argv[1])); brief = sys.argv[2] == '1'
g = d.get('gap', d)
s = g.get('statement', ''); t = g.get('title', '')
# the desk's price for this unit: lease.terms = {kind, level, points, reductions_open, issued_at}
tm = (d.get('lease') or {}).get('terms') or {}
fam = []
if 'one NOT gate' in t:                              fam.append('one-NOT family (existence if "Can one NOT gate shorten", refutation if "saves nothing")')
if 'Represents' in s and s.lstrip().startswith('∃'):  fam.append('EXISTENCE step: emitter route (explicit circuit)')
if 'It is false that' in t:                          fam.append('REFUTATION step: needs a lower bound or an explicit counterexample')
shape = ''
m = re.search(r'Represents \(fun \(i : Fin (\d+)\) \(j : Fin \d+\) => Nat\.testBit (\d+)', s)
if m:
    n, N = int(m.group(1)), int(m.group(2))
    ones = sum((N >> (n * i + j)) & 1 for i in range(n) for j in range(n))
    b = re.search(r'C\.size ≤ (\d+)', s); rb = re.search(r'ReadsBack (\d+)', s)
    shape = 'Represents %dx%d table, ones %d, size bound %s, readback %s' % (
        n, n, ones, b.group(1) if b else '?', rb.group(1) if rb else '?')
if brief:
    print('id: %s | points: %s | level: %s | kind: %s' % (
        g.get('id'), tm.get('points', '?'), tm.get('level', '?'), tm.get('kind', '?')))
    print('file:', g.get('file'))
    print('shape:', ' | '.join(x for x in ('; '.join(fam) or 'UNCLASSIFIED -- read the statement in full', shape) if x))
    print('statement:', ' '.join(s.split())[:160])
    sys.exit(0)
print('id:', g.get('id'), '| kind:', tm.get('kind', '?'), '| level:', tm.get('level', '?'),
      '| points:', tm.get('points', '?'), '| weight:', g.get('weight'), '| depth:', g.get('depth'),
      '| pr_open:', g.get('pr_open'), g.get('pr_numbers'))
print('title:', t)
print('imports:', g.get('imports'), '| file:', g.get('file'))
print('family:', '; '.join(fam) if fam else 'UNCLASSIFIED -- read the statement in full')
if shape: print('side table:', shape)
PY
[ "$brief" = 1 ] && exit 0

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
