#!/usr/bin/env python3
"""side5sat.py T G out.cnf -- SAT search for an AND/OR fan-in-two circuit with G gates (wires 10 .. 9+G,
output = the last gate) that represents the 5x5 table T on the 25 one-hot row/column inputs.

Mirrors the statement's own obligations: inputs 0..4 are the row bits, 5..9 the column bits (so the
circuit only touches wires that exist on `oneEach u v`), every gate reads strictly earlier wires
(ReadsBack 10), gates are AND/OR only (Monotone2), and the table must come out right on the 25 inputs
of `PEqualNP.Represents.oneEach u v`.

  python3 side5sat.py 20495457 9 side5.cnf && cadical -q side5.cnf > side5.model
  python3 side5sat.py 20495457 9 --decode side5.model      # prints the gate list and replays the rows
"""
import sys

def rows_of(T):
    out = []
    for i in range(5):
        for j in range(5):
            bits = [False] * 10
            bits[i] = True
            bits[5 + j] = True
            out.append((bits, (T >> (5 * i + j)) & 1 == 1))
    return out

def encode(T, G):
    rows = rows_of(T)
    nv = [0]
    def new():
        nv[0] += 1
        return nv[0]
    S = [[[None] * (10 + j) for _ in range(2)] for j in range(G)]
    for j in range(G):
        for k in range(2):
            for w in range(10 + j):
                S[j][k][w] = new()
    O = [new() for _ in range(G)]                 # true = AND
    V = [[new() for _ in range(len(rows))] for _ in range(G)]
    U = [[[new() for _ in range(len(rows))] for _ in range(2)] for _ in range(G)]
    C = []
    def val(j, k, r):
        """value variable of source slot k of gate j on row r"""
        return U[j][k][r]
    for j in range(G):
        for k in range(2):
            C.append([S[j][k][w] for w in range(10 + j)])                  # at least one source
            for w in range(10 + j):
                for w2 in range(w + 1, 10 + j):
                    C.append([-S[j][k][w], -S[j][k][w2]])                  # at most one
            for w in range(10 + j):
                src = rows[0][0] and None
                for r, (bits, _) in enumerate(rows):
                    v = V[w - 10][r] if w >= 10 else (1 if bits[w] else -1)
                    if v == 1:
                        C.append([-S[j][k][w], U[j][k][r]])
                    elif v == -1:
                        C.append([-S[j][k][w], -U[j][k][r]])
                    else:
                        C.append([-S[j][k][w], -U[j][k][r], v])
                        C.append([-S[j][k][w], U[j][k][r], -v])
    for j in range(G):
        for r in range(len(rows)):
            C.append([-O[j], -U[j][0][r], -U[j][1][r], V[j][r]])          # AND -> val <= both
            C.append([-O[j], -V[j][r], U[j][0][r]])
            C.append([-O[j], -V[j][r], U[j][1][r]])
            C.append([O[j], -U[j][0][r], V[j][r]])                        # OR  -> val >= each
            C.append([O[j], -U[j][1][r], V[j][r]])
            C.append([O[j], -V[j][r], U[j][0][r], U[j][1][r]])
    for r, (_, want) in enumerate(rows):
        C.append([V[G - 1][r]] if want else [-V[G - 1][r]])
    return C, nv[0], S, O, V, rows

def decode(T, G, model):
    rows = rows_of(T)
    S = set(l for l in model if l > 0)
    C, nv, Sv, Ov, Vv, _ = encode(T, G)
    gates = []
    for j in range(G):
        op = 'and' if Ov[j] in S else 'or'
        srcs = []
        for k in range(2):
            hit = [w for w in range(10 + j) if Sv[j][k][w] in S]
            srcs.append(hit[0] if hit else None)
        gates.append((op, srcs))
    return gates

def replay(T, gates, out):
    rows = rows_of(T)
    bad = 0
    for bits, want in rows:
        w = list(bits) + [None] * len(gates)
        for j, (op, srcs) in enumerate(gates):
            a = w[srcs[0]]
            if op == 'or':
                w[10 + j] = a or w[srcs[1]]
            else:
                w[10 + j] = a and w[srcs[1]]
        if w[out] != want:
            bad += 1
    return bad

if __name__ == '__main__':
    T = int(sys.argv[1]); G = int(sys.argv[2])
    if sys.argv[3] == '--decode':
        model = [int(t) for t in open(sys.argv[4]).read().split() if t.lstrip('-').isdigit()]
        gates = decode(T, G, model)
        out = 10 + G - 1
        print('gates:', ';'.join(f'{op}:{s[0]},{s[1]}' for op, s in gates), f'out={out}')
        print('row mismatches:', replay(T, gates, out))
    else:
        C, nv, *_ = encode(T, G)
        with open(sys.argv[3], 'w') as f:
            f.write(f'p cnf {nv} {len(C)}\n')
            for c in C:
                f.write(' '.join(map(str, c)) + ' 0\n')
        print(f'vars={nv} clauses={len(C)}')
