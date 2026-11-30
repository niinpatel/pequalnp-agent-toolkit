#!/usr/bin/env python3
"""L-meta-19061: a verified 22-gate AND/OR circuit for the 16-to-4 one-hot binary encoder.

The unit (weight 90) asks for `∃ C, Monotone2 C ∧ C.size ≤ 21 ∧ ∀ v : Fin 4, ∃ w, ∀ p : Fin 16,
(C.wires (ofFn (fun q => decide (q = p)))).getD w false = Nat.testBit p.val v.val` — i.e. four wires
carrying the four bits of the one-hot index, in one monotone circuit of at most 21 gates.

Inputs are the 16 one-hot literals `p0..p15` (wire q = "the index is q"), 16 rows.  A gate is `op:a,b`
over earlier wires; wire 16+k is gate k.  This file replays a 22-gate circuit and asserts that wires
30, 37, 35, 36 carry bits 0, 1, 2, 3 of p on every row, so the bound of 21 is exactly one gate below a
verified construction.
"""
NIN, R = 16, 16
BITS = [sum(((p >> v) & 1) << p for p in range(R)) for v in range(4)]
GATES = [('or', 10, 11), ('or', 4, 7), ('or', 12, 17), ('or', 14, 15), ('or', 8, 16), ('or', 3, 7),
         ('or', 1, 21), ('or', 15, 5), ('or', 12, 20), ('or', 11, 9), ('or', 13, 18), ('or', 5, 26),
         ('or', 13, 25), ('or', 28, 23), ('or', 22, 29), ('or', 2, 21), ('or', 6, 19), ('or', 32, 31),
         ('or', 24, 19), ('or', 32, 27), ('or', 34, 28), ('or', 16, 33)]
WIRES = [30, 37, 35, 36]          # bit 0, 1, 2, 3
def replay(gates):
    vals = [1 << q for q in range(NIN)]
    for op, a, b in gates:
        vals.append((vals[a] & vals[b]) if op == 'and' else (vals[a] | vals[b]))
    return vals
if __name__ == '__main__':
    vals = replay(GATES)
    print(f'gates={len(GATES)} wires={len(vals)}')
    for v, w in enumerate(WIRES):
        assert vals[w] == BITS[v], f'bit {v} wrong at wire {w}'
        print(f'  bit {v} <- wire {w}: ok')
    assert len(vals) == NIN + len(GATES)
    print('OK 22-gate encoder: all four bits are wires of one circuit')
