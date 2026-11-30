#!/usr/bin/env python3
"""decode a gennot/gennot_tt model: n s TT model.txt -> Lean gate list + verification on all 2^n rows."""
import sys
n, s, TT, path = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
R = 1 << n; A = R + n + s + 2
val = set()
for line in open(path):
    if line.startswith('v'):
        val |= {int(x) for x in line.split()[1:] if x != '0'}
def T(kd, j, a): return ((kd * (s + 1) + j) * A + a + 1) in val
gates = []
for j in range(s):
    ops = [a for a in range(4) if T(0, j, a)]
    assert len(ops) >= 1, (j, 'no op')
    a = ops[0]
    s1 = [k for k in range(n + j + 1) if T(1, j, k)]
    s2 = [k for k in range(n + j + 1) if T(2, j, k)]
    if a == 0: gates.append(('AND', [s1[0], s2[0]]))
    elif a == 1: gates.append(('OR', [s1[0], s2[0]]))
    elif a == 2: gates.append(('TRUE', []))
    else: gates.append(('NOT', [s1[0]]))
so = [k for k in range(n + s + 1) if T(6, 0, k)]
assert len(so) == 1, so
out = so[0]
ok = True
for r in range(R):
    w = [(r >> i) & 1 == 1 for i in range(n)]
    for op, ins in gates:
        v = [w[i] if i < len(w) else False for i in ins]
        if op == 'AND': w.append(all(v))
        elif op == 'OR': w.append(any(v))
        elif op == 'TRUE': w.append(True)
        else: w.append(not v[0])
    got = w[out] if out < len(w) else False
    want = (TT >> r) & 1 == 1
    if got != want: ok = False; print('MISMATCH row', r, got, want)
print('gates:', gates, 'output:', out, 'verify:', 'OK' if ok else 'FAILED')
lean = '⟨[' + ', '.join(
    ('⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩' if op == 'TRUE' else
     '⟨PEqualNP.CircuitLowerBounds.GateOp.%s, [%s]⟩' % (op.lower(), ', '.join(map(str, ins))))
    for op, ins in gates) + '], %d⟩' % out
print('LEAN:', lean)
print('size:', len(gates))
