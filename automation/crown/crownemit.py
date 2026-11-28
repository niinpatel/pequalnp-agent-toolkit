#!/usr/bin/env python3
"""crownemit.py <gap id> <t2 json> <out.lean>: Lean proof of a posted crown step
  PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) B
from a monotone T2 circuit found by t2syn.py (inputs m, real gates s'):
  z_i = x_i OR y_i (n gates; wires 0..n-1 left, n..2n-1 right, gate j writes wire 2n+j), then
  m = n  : the T2 circuit on z_0..z_{n-1}
  m = n-2: T2_m(z_0..z_{m-3}, R0, R1) OR (C0 AND C1), with R0 = z4'|z5', R1 = z6'|z7', C0 = z4'|z6', C1 = z5'|z7'
           over the last four z's (a 2 x 2 grid; the m-2 others are 'lone'): n + 4 + s' + 2 gates.
Checks: statement text equals gaps.json's byte for byte; gate count <= B; the circuit represents the crown on all
n^2 one-each inputs (Python evaluation, same semantics as Circuit.eval for AND/OR).  Format of the merged
L_meta_18262 proof (explicit gate list, rcases/simp for Monotone2, decide +kernel for Represents)."""
import sys, json, re
gid, tjs, out = sys.argv[1], sys.argv[2], sys.argv[3]
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN
G = {g['id']: g for g in json.load(open(RUN + '/cache/gaps.json'))['gaps']}
g = G[gid]; st = g['statement']
import os
if os.environ.get('CROWN_TEST_BOUND'):  # test only: compile the template against a weaker bound
    st = re.sub(r'\d+$', os.environ['CROWN_TEST_BOUND'], st)
mm = re.fullmatch(r'PEqualNP\.Represents\.RepSizeAtMost \(fun u v : Fin (\d+) => decide \(u ≠ v\)\) (\d+)', st)
assert mm, f'unexpected statement: {st}'
n, B = int(mm.group(1)), int(mm.group(2))
assert g['module'] == 'PEqualNP.Outside.' + gid.replace('-', '_') and g['imports'] in (['PEqualNP.Defs'], "['PEqualNP.Defs']")
t = json.load(open(tjs)); m = t['m']
gates = []  # (op, a, b) over the crown's wire numbering
def add(op, a, b):
    gates.append((op, a, b)); return 2 * n + len(gates) - 1
z = [add('or', i, n + i) for i in range(n)]
def t2(ins):  # copy the t2syn circuit onto wires ins; drop padding gates (constant, never read)
    w = list(ins) + [None] * len(t['gates'])
    for j, (op, a, b) in enumerate(t['gates']):
        if op == 2: continue
        assert op in (0, 1) and w[a] is not None and w[b] is not None
        w[m + j] = add('and' if op == 0 else 'or', w[a], w[b])
    assert w[t['out']] is not None
    return w[t['out']]
if m == n:
    o = t2(z)
elif m == n - 2:
    a4, a5, a6, a7 = z[n - 4:]
    r0, r1, c0, c1 = add('or', a4, a5), add('or', a6, a7), add('or', a4, a6), add('or', a5, a7)
    o = add('or', t2(z[:n - 4] + [r0, r1]), add('and', c0, c1))
else:
    raise SystemExit(f'no construction from m={m} to n={n}')
def ev(u, v):
    w = [0] * (2 * n); w[u] = 1; w[n + v] = 1
    for op, a, b in gates: w.append(w[a] & w[b] if op == 'and' else w[a] | w[b])
    return w[o]
assert all(a < 2 * n + j and b < 2 * n + j and a != b for j, (_, a, b) in enumerate(gates))
assert all(ev(u, v) == int(u != v) for u in range(n) for v in range(n)), 'circuit does not represent the crown'
assert len(gates) <= B, f'{len(gates)} gates > {B}'
mod = gid.replace('-', '_'); ns = 'PEqualNP.Outside.' + mod
gl = ', '.join(f'⟨GateOp.{op}, [{a}, {b}]⟩' for op, a, b in gates)
src = f'''import PEqualNP.Defs

namespace {ns}
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def circ : Circuit := ⟨[{gl}], {o}⟩
theorem mono : Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {' | '.join(['rfl'] * len(gates))} <;> simp
theorem rep : Represents (fun u v : Fin {n} => decide (u ≠ v)) circ := by decide +kernel
end {ns}

theorem {ns} : {st} := by
  exact ⟨{ns}.circ, {ns}.mono, by decide, {ns}.rep⟩
'''
assert '"' not in src and src.count('import') == 1
open(out, 'w').write(src)
print(f'{gid}: n={n} bound={B} gates={len(gates)} output={o} -> {out}')
