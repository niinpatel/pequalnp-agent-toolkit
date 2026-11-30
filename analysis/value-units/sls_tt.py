#!/usr/bin/env python3
"""sls_tt.py N TT S [--secs T] [--seed R] -- stochastic search for a fan-in-two AND/OR/NOT circuit.

Prints the best circuit found for the truth table TT (an N-input function as a 2^N-bit integer) using
exactly S gates (unused gates allowed), or 'no circuit' if the time runs out. Objective: the number of
input rows where the circuit output differs from the table. Moves: resample one gate's op and sources;
restarts from the current best. Used to sharpen a value unit's upper bound when the LRAT certificate for
the size below is out of reach (see README.md, "why the certificate is the wall").
"""
import random, sys

def run(n, tt, S, secs, seed):
    R = 1 << n
    rnd = random.Random(seed)
    tb = [(tt >> r) & 1 for r in range(R)]
    worst = R

    def build(gates):
        vals = [[(r >> k) & 1 for r in range(R)] for k in range(n)]
        for op, s1, s2 in gates:
            a = vals[s1]
            if op == 'not': v = [1 - x for x in a]
            elif op == 'and': v = [x & y for x, y in zip(a, vals[s2])]
            elif op == 'or': v = [x | y for x, y in zip(a, vals[s2])]
            else: v = [0] * R
            vals.append(v)
        return vals

    def score(gates, out):
        v = build(gates)[out]
        return sum(1 for r in range(R) if v[r] != tb[r]), v

    def fresh():
        g = []
        for j in range(S):
            w = n + j
            op = rnd.choice(['and', 'or', 'and', 'or', 'not'])
            s1 = rnd.randrange(w)
            s2 = rnd.randrange(w) if op != 'not' else 0
            g.append((op, s1, s2))
        return g, rnd.randrange(n + S)

    best = None
    import time
    end = time.time() + secs
    while time.time() < end:
        g, out = fresh()
        cur, v = score(g, out)
        T = 3.0
        while time.time() < end and cur > 0:
            j = rnd.randrange(S)
            op, s1, s2 = g[j]
            w = n + j
            if rnd.random() < 0.15:
                no, n1, n2 = rnd.choice(['and', 'or', 'and', 'or', 'not']), rnd.randrange(w), rnd.randrange(w)
            else:
                no = op
                n1 = rnd.randrange(w) if rnd.random() < 0.5 else s1
                n2 = (rnd.randrange(w) if rnd.random() < 0.5 else s2) if op != 'not' else 0
            if no == 'not': n2 = 0
            ng = list(g); ng[j] = (no, n1, n2)
            nc, nv = score(ng, out)
            if nc <= cur or rnd.random() < 0.02 * T:
                g, cur, v = ng, nc, nv
            T = max(0.2, T * 0.9995)
        if cur == 0:
            return g, out, True
        if best is None or cur < best[0]: best = (cur, g, out)
    return best[1], best[2], False

def main():
    n, tt, S = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    secs = float(sys.argv[sys.argv.index('--secs') + 1]) if '--secs' in sys.argv else 60
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    g, out, ok = run(n, tt, S, secs, seed)
    if ok:
        print(f'SAT s={S}', [(o, a, b) for o, a, b in g], f'out {out}')
        return 0
    R = 1 << n
    vals = [[(r >> k) & 1 for r in range(R)] for k in range(n)]
    for op, s1, s2 in g:
        a = vals[s1]
        if op == 'not': v = [1 - x for x in a]
        elif op == 'and': v = [x & y for x, y in zip(a, vals[s2])]
        else: v = [x | y for x, y in zip(a, vals[s2])]
        vals.append(v)
    v = vals[out]
    bad = sum(1 for r in range(R) if v[r] != ((tt >> r) & 1))
    print(f'no circuit at s={S} in {secs:.0f}s (best {bad}/{R} rows wrong)')
    return 1

if __name__ == '__main__':
    sys.exit(main())
