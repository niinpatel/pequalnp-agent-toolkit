#!/usr/bin/env python3
"""mkvalue.py GAP K MODEL SKELETON OUT -- EMIT2_ARGS...

Assemble a value unit `HasCircuitSize 6 f K ∧ ∀ t, HasCircuitSize 6 f t → K ≤ t`:

* the existence half is a K-gate circuit decoded from a gennot SAT model (checked by replay on all 64
  rows before anything is written);
* the lower bound half is the frontier engine's `lb : ∀ s, HasCircuitSize 6 f s → K ≤ s`, written by
  `emit2.py` together with the framework and its certificate(s) — `direct` (one certificate, cap = K-1)
  or `elim2` (gate elimination at one input, two certificates on the 5-input restrictions);
* `emit2.py`'s own final theorem is the ∀∃ form, so it is swapped for the value form; its `lb` is
  stated over `idx6` while the posted statement uses `tableIndex`, and `sum_eq6` bridges the two.

Usage:
  mkvalue.py <gap id> <K> <model> <skeleton.lean> <out.lean> direct <cert.json>
  mkvalue.py <gap id> <K> <model> <skeleton.lean> <out.lean> elim2 <P> <DEPROW> <cert0> <cert1>
"""
import json
import os
import re
import subprocess
import sys

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import SCRATCH          # repo-wide constants; see automation/tools/pnp_config.py

TOOLS = os.path.join(SCRATCH, 'tools')  # the deployed engine (runcert.py, emit2.py, ...)

def decode(n, s, TT, path):
    R = 1 << n
    A = R + n + s + 2
    val = set()
    for line in open(path):
        for tok in line.replace('v', ' ').split():
            if tok.lstrip('-').isdigit() and int(tok) > 0:
                val.add(int(tok))
    def T(kd, j, a):
        return ((kd * (s + 1) + j) * A + a + 1) in val
    gates = []
    for j in range(s):
        ops = [a for a in range(4) if T(0, j, a)]
        if not ops:
            sys.exit(f'gate {j} has no op in the model')
        a = ops[0]
        s1 = [k for k in range(n + j + 1) if T(1, j, k)]
        s2 = [k for k in range(n + j + 1) if T(2, j, k)]
        if a == 0:
            gates.append(('and', [s1[0], s2[0]]))
        elif a == 1:
            gates.append(('or', [s1[0], s2[0]]))
        elif a == 2:
            gates.append(('true', []))
        else:
            gates.append(('not', [s1[0]]))
    out = [k for k in range(n + s + 1) if T(6, 0, k)]
    if len(out) != 1:
        sys.exit(f'no unique output wire: {out}')
    return gates, out[0]

def replay(n, TT, gates, out):
    bad = 0
    for r in range(1 << n):
        w = [(r >> i) & 1 == 1 for i in range(n)]
        for op, ins in gates:
            v = [w[i] if i < len(w) else False for i in ins]
            if op == 'and':
                w.append(all(v) if v else False)
            elif op == 'or':
                w.append(any(v) if v else False)
            elif op == 'true':
                w.append(True)
            else:
                w.append(not v[0])
        if w[out] != ((TT >> r) & 1 == 1):
            bad += 1
    return bad

if __name__ == '__main__':
    gap, K, model, skel, out = sys.argv[1:6]
    emit_args = sys.argv[6:]
    K = int(K)
    g = json.load(open(gap))['gap']
    blob = json.dumps(g)
    m = re.search(r'testBit \((\d+)\)', blob) or re.search(r'\((\d{6,}) : ℕ\)', blob) or re.search(r'(\d{10,})', blob)
    TT = int(m.group(1))
    n = 6
    gates, ow = decode(n, K, TT, model)
    bad = replay(n, TT, gates, ow)
    print(f'decoded {len(gates)} gates, output wire {ow}, row mismatches {bad}')
    if bad or len(gates) != K:
        sys.exit('the model does not compute the table (or has the wrong size); refusing to write')
    circ = ';'.join(f'{op}:{ins[0]},{ins[1]}' for op, ins in gates)
    mod = os.path.basename(skel).removesuffix('.lean')
    aux = os.path.join(os.path.dirname(os.path.abspath(out)), 'aux.lean')
    r = subprocess.run([sys.executable, os.path.join(TOOLS, 'emit2.py'), mod, str(TT), circ, str(ow),
                        aux] + emit_args, capture_output=True, text=True)
    print(r.stdout.strip()[-200:], r.stderr.strip()[-300:])
    if r.returncode != 0:
        sys.exit('emit2 failed')
    txt = open(aux).read()
    head = txt[:txt.index('set_option maxRecDepth 100000 in\ntheorem main')]
    ns = f'PEqualNP.Outside.{mod}_aux'
    stmt = re.search(r'theorem PEqualNP\.Outside\.\S+ : \((.*)\) := by\s*\n\s*sorry', open(skel).read(), re.S).group(1)
    fdef = f'(fun x : Fin 6 → Bool => Nat.testBit ({TT}) (idx6 x))'
    gl = ', '.join('⟨.' + op + ', [' + ','.join(map(str, ins)) + ']⟩' for op, ins in gates)
    body = f'''set_option maxRecDepth 100000 in
def C : Circuit := ⟨[{gl}], {ow}⟩

theorem val : PEqualNP.MetaComplexity.HasCircuitSize 6 {fdef} {K} ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 {fdef} t → {K} ≤ t :=
  ⟨⟨C, by simp [PEqualNP.MetaComplexity.FanInTwo, C], by decide +kernel, by decide +kernel⟩, lb⟩

end {ns}

theorem PEqualNP.Outside.{mod} : ({stmt}) := by
  simp only [PEqualNP.MetaComplexity.tableIndex, {ns}.sum_eq6]
  exact {ns}.val
'''
    open(out, 'w').write(head + body)
    print('wrote', out, os.path.getsize(out), 'bytes')
