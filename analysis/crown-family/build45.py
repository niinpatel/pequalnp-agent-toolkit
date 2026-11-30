#!/usr/bin/env python3
"""build45.py [n] -- the crown ladder's best known construction, built and verified on every input.

The crown on n + n inputs: A u v = (u <> v), constrained only on the n*n one-hot inputs (exactly one
left vertex and one right vertex on).  Construction for n = 13, the one the desk describes ("one OR per
index, 12 indices on a 3 by 4 grid and one alone, row and column ORs, two-of on each, one final OR"):

    p_i  = x_i or y_i                                  n gates
    R_r  = OR of p over grid row r                     cells - rows gates
    C_c  = OR of p over grid column c                  cells - cols gates
    f    = T2(R, p_alone) or T2(C)                     T2(rows+1) + T2(cols) + 1 gates

Two distinct indices always differ in grid row or column, and the alone atom sits in its own row, so
every pair is separated.  T2(m) ("at least two of m") uses the cheap shapes: 1 gate for m=2, 4 for
m=3, and the halving form T2(A) or T2(B) or (Or A and Or B) above that (7 for m=4).

n = 13 gives 3 x 4 + 1: 13 + 9 + 8 + 7 + 7 + 1 = 45 gates, the number the desk holds.  Exhausting this
family (rows x cols x cells placed, T2 by prefix chains or by halving) makes 45 the floor for n = 13,
so this shape cannot reach the posted bound 44; a 44-gate circuit, if it exists, needs another shape.

Wire numbering: inputs 0..2n-1 (x then y), gate j writes wire 2n + j.
Usage: build45.py [n]; prints size, output wire and mismatches on all n*n constrained inputs.
"""
import sys

def T2(gates, ins):
    """append gates for 'at least two of ins'; ins are WIRE indices; return the wire"""
    n = len(ins)
    if n <= 1: return None
    add = lambda op, a, b: (gates.append((op, [a, b])), 2 * NN + len(gates) - 1)[1]
    if n == 2: return add('and', ins[0], ins[1])
    if n == 3:
        u = add('or', ins[0], ins[1]); v = add('and', ins[0], ins[1]); w = add('and', ins[2], u)
        return add('or', v, w)
    k = n // 2
    A, B = ins[:k], ins[k:]
    ta = T2(gates, A); tb = T2(gates, B)
    def orell(xs):
        cur = xs[0]
        for t in xs[1:]: cur = add('or', cur, t)
        return cur
    oa = orell(A); ob = orell(B)
    w = add('and', oa, ob); s = add('or', ta, tb)
    return add('or', s, w)

NN = 0
def build(n, rows, cols):
    global NN
    NN = n
    gates = [('or', [i, n + i]) for i in range(n)]           # p_i, gate i -> wire 2n+i
    pw = lambda i: 2 * n + i                                  # wire of p_i
    cells = rows * cols
    alone = n - 1
    add = lambda op, a, b: (gates.append((op, [a, b])), 2 * n + len(gates) - 1)[1]
    def orell(ws):
        cur = ws[0]
        for t in ws[1:]: cur = add('or', cur, t)
        return cur
    roww = [orell([pw(r * cols + c) for c in range(cols)]) for r in range(rows)]
    colw = [orell([pw(r * cols + c) for r in range(rows)]) for c in range(cols)]
    a = T2(gates, roww + [pw(alone)])
    b = T2(gates, colw)
    return gates, add('or', a, b)

def verify(n, gates, out):
    bad = []
    for u in range(n):
        for v in range(n):
            w = [False] * (2 * n)
            w[u] = True; w[n + v] = True
            for op, ins in gates:
                w.append((w[ins[0]] or w[ins[1]]) if op == 'or' else (w[ins[0]] and w[ins[1]]))
            if w[out] != (u != v): bad.append((u, v, w[out]))
    return bad

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    results = []
    for rows in range(1, 6):
        for cols in range(1, 6):
            if rows * cols + 1 != n: continue
            gates, out = build(n, rows, cols)
            bad = verify(n, gates, out)
            results.append((len(gates), rows, cols, bad, gates, out))
            print(f'n={n}, {rows}x{cols}+1: {len(gates)} gates, mismatches {len(bad)}'
                  + (f' (first {bad[:3]})' if bad else ''))
    ok = [r for r in results if not r[3]]
    if ok:
        size, rows, cols, _, gates, out = min(ok)
        print(f'best verified: {size} gates ({rows}x{cols}+1), output wire {out}; posted bound for n={n} is 44')
        print('gate list:', ', '.join(f'({op},{ins})' for op, ins in gates))
