#!/usr/bin/env python3
"""L-clb-212: verify the 16-gate shared monotone circuit (table 1981 and its complement).

Inputs are 8 one-hot bits u0..u3, v0..v3 (16 valid rows).  A circuit is a list of
(op, a, b) gates over the wire index space: wires 0..7 are the inputs, wire 8+k is
gate k.  `T` is (1981 >> (4*i + j)) & 1 on row (i, j), exactly the table with row
masks 13, 11, 7, 0.

The point of the file: T alone costs 10 gates by factoring the rows of the matrix
(c_i = u_i AND rowmask_i) instead of summing its 9 cells (9 ANDs + 8 ORs = 17),
and the complement costs 6, so 16 gates carry both.  The posted bound of 15 is
one gate short of this construction.
"""
ROWS = [(i, j) for i in range(4) for j in range(4)]
LAB = sum((((1981 >> (4 * i + j)) & 1) << r) for r, (i, j) in enumerate(ROWS))
INP = []
for w in range(8):
    m = 0
    for r, (i, j) in enumerate(ROWS):
        if (i if w < 4 else j) == (w if w < 4 else w - 4):
            m |= 1 << r
    INP.append(m)
GATES = [('OR', 4, 7), ('OR', 8, 6), ('OR', 8, 5), ('OR', 4, 5), ('OR', 11, 6),
         ('AND', 0, 9), ('AND', 1, 10), ('AND', 2, 12), ('OR', 13, 14), ('OR', 16, 15),
         ('AND', 0, 5), ('AND', 1, 6), ('AND', 2, 7), ('OR', 18, 19), ('OR', 21, 20), ('OR', 22, 3)]
def replay(gates):
    vals = list(INP)
    for op, a, b in gates:
        vals.append((vals[a] & vals[b]) if op == 'AND' else (vals[a] | vals[b]))
    return vals
if __name__ == '__main__':
    vals = replay(GATES)
    tw = [i for i, v in enumerate(vals) if v == LAB]
    nw = [i for i, v in enumerate(vals) if v == ((~LAB) & 0xFFFF)]
    print(f'gates={len(GATES)} wires={len(vals)} T@{tw} notT@{nw}')
    assert tw and nw, 'replay failed'
    assert len(vals) == 8 + len(GATES)
    print('OK 16-gate shared circuit carries T and its complement')
