#!/usr/bin/env python3
"""emit_crown.py <gap id> <model file> <atom size s> -- turn a solved crown model into the Lean witness.

The crown unit (L-meta-18818 and the rest of the ladder) asks for a fan-in-two AND/OR circuit with at
most K gates that represents A u v = decide (u <> v) on n + n inputs, constrained only on the n * n
one-hot inputs.  A cheap search space for it: the n atoms p_i = x_i or y_i (one gate each), so a
circuit of n + s gates over the atoms is a circuit of n + s gates over the 2n inputs.  This script
decodes such an atom-space model (produced by gennot_rows.py with n = the number of atoms and rows =
one-hot and two-of-one-hot vectors), expands the atoms, verifies the result on every constrained input,
and writes the proof into the clone at gap.file.

Exit codes: 0 written, 2 bad input, 3 verification failed.
"""
import json, os, re, sys

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import CLONE            # repo-wide constants; see automation/tools/pnp_config.py

def decode(model, n, s):
    R = 1 << n; A = R + n + s + 2
    val = set()
    for line in open(model):
        if line.startswith('v'):
            val |= {int(x) for x in line.split()[1:] if x != '0'}
    T = lambda kd, j, a: ((kd * (s + 1) + j) * A + a + 1) in val
    gates = []
    for j in range(s):
        ops = [a for a in range(4) if T(0, j, a)]
        if not ops: return None
        a = ops[0]
        s1 = [k for k in range(n + j + 1) if T(1, j, k)]
        s2 = [k for k in range(n + j + 1) if T(2, j, k)]
        if a == 0: gates.append(('and', [s1[0], s2[0]]))
        elif a == 1: gates.append(('or', [s1[0], s2[0]]))
        elif a == 2: gates.append(('and', []))
        else: gates.append(('not', [s1[0]]))
    out = [k for k in range(n + s + 1) if T(6, 0, k)]
    return (gates, out[0] if out else None)

def main():
    gid, model, s = sys.argv[1], sys.argv[2], int(sys.argv[3])
    g = json.load(open(os.path.join(CLONE, '.pnp', gid + '.json'))); g = g.get('gap', g)
    n = int(re.search(r'Fin (\d+)', g.get('statement') or '').group(1))
    dec = decode(model, n, s)
    if dec is None:
        print('no complete model'); return 2
    gates, out = dec
    if out is None:
        print('no output wire in the model'); return 2
    # expand: the n atoms p_i = x_i or y_i, atom-space wires shifted by n
    full = [('or', [i, n + i]) for i in range(n)]
    for op, ins in gates:
        if op == 'not':
            print('a NOT gate in the model: not a monotone witness'); return 3
        if op == 'and' and not ins:
            full.append(('and', []))
        else:
            full.append((op, [n + a for a in ins]))
    outw = n + out
    # verify on every constrained input (one x and one y set)
    bad = 0
    for u in range(n):
        for v in range(n):
            w = [False] * (n + n)
            w[u] = True; w[n + v] = True
            for op, ins in full:
                if op == 'or': w.append(any(w[i] for i in ins) if ins else False)
                elif op == 'and': w.append(all(w[i] for i in ins) if ins else True)
                else: w.append(not w[ins[0]])
            got = w[outw] if outw < len(w) else False
            if got != (u != v): bad += 1
    print(f'{gid}: {len(full)} gates, output wire {outw}, mismatches on {n*n} one-hot inputs: {bad}')
    if bad: return 3
    # Lean
    def gate(op, ins):
        return ('⟨PEqualNP.CircuitLowerBounds.GateOp.%s, [%s]⟩' % (op, ', '.join(map(str, ins))))
    lst = ', '.join(gate(op, ins) for op, ins in full)
    stmt = 'PEqualNP.Represents.RepSizeAtMost (fun u v : Fin %d => decide (u ≠ v)) %d' % (n, len(full))
    ns = 'PEqualNP.Outside.' + gid.replace('-', '_')
    src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[{lst}], {outw}⟩

theorem fan : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {' | '.join(['rfl'] * len(full))} <;> simp

theorem sz : C.size ≤ {len(full)} := by
  decide

theorem rep : PEqualNP.Represents.Represents (fun u v : Fin {n} => decide (u ≠ v)) C := by
  decide

end {ns}

theorem {ns} : ({stmt}) :=
  ⟨{ns}.C, {ns}.fan, {ns}.sz, {ns}.rep⟩
'''
    target = os.path.join(CLONE, g.get('file') or '')
    open(target, 'w', encoding='utf-8', newline='\n').write(src)
    print(f'wrote {target} ({len(src)} bytes)')
    return 0

if __name__ == '__main__':
    sys.exit(main())
