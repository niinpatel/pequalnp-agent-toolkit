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
s = g.get('statement') or ''; t = g.get('title') or ''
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
    if g.get('kind') == 'value':
        print('file:', g.get('file_form'), '(no file until k is chosen: tools/pnp.sh value %s <k>)' % g.get('id'))
        print('value: the least k in 0..%s, the template holds @@VALUE@@ %s time(s)' % (
            g.get('value_max'), g.get('value_holes')))
        print('template:', ' '.join(str(g.get('template') or '').split())[:160])
        sys.exit(0)
    print('file:', g.get('file'))
    print('shape:', ' | '.join(x for x in ('; '.join(fam) or 'UNCLASSIFIED -- read the statement in full', shape) if x))
    print('statement:', ' '.join(s.split())[:160])
    sys.exit(0)
print('id:', g.get('id'), '| kind:', tm.get('kind', '?'), '| level:', tm.get('level', '?'),
      '| points:', tm.get('points', '?'), '| weight:', g.get('weight'), '| depth:', g.get('depth'),
      '| pr_open:', g.get('pr_open'), g.get('pr_numbers'), '| reductions_open:', tm.get('reductions_open'))
print('title:', t)
if g.get('kind') == 'value':
    # No statement and no file: the statement is this template with every @@VALUE@@ replaced by the k you choose.
    print('file:', g.get('file_form'), '| value_max:', g.get('value_max'), '| value_holes:', g.get('value_holes'))
    print('value_max_why:', g.get('value_max_why'))
    print('template:', ' '.join(str(g.get('template') or '').split()))
    print('family: VALUE unit -- choose the least k, then tools/pnp.sh value %s <k>' % g.get('id'))
    sys.exit(0)
print('imports:', g.get('imports'), '| file:', g.get('file'))
print('family:', '; '.join(fam) if fam else 'UNCLASSIFIED -- read the statement in full')
if shape: print('side table:', shape)
PY
[ "$brief" = 1 ] && exit 0

route=$(python3 - "$J" <<'PY'
import json, sys, re
g = json.load(open(sys.argv[1])); g = g.get('gap', g)
if g.get('kind') == 'value':
    print('value'); raise SystemExit
s = g.get('statement') or ''; t = g.get('title') or ''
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
  value)
    echo "--- value unit: the statement is the desk's template with every @@VALUE@@ replaced by k; the file is"
    echo "    V_<gap>__k<k>.lean and must carry the LEAST k in 0..value_max for which it holds. Pick k, then"
    echo "    tools/pnp.sh value $id <k>   (writes the file and records it), then localcheck.sh $id, then submit.sh $id"
    ;;
  *)
    echo "--- no automatic attempt for this shape; read gap.statement in full"
    ;;
esac
