#!/usr/bin/env python3
"""CNF of the circuit link for the one-hot `Fin 6 x Fin 6` family, on the 36 promised rows only.

The posted value units of this family state

  Represents (fun (i j : Fin 6) => Nat.testBit T (6 * i.val + j.val)) C

and `Represents` (PEqualNP.Defs.Represents) constrains `C.eval` only on the twelve-input word
`oneEach u v`: six one-hot row bits followed by six one-hot column bits.  Only 36 of the 4096 inputs
words are promised, so a ladder that constrains all rows decides a *different* (stronger) statement -
`genmono_tt.py` and `gennot_tt.py` do exactly that, which is right for the full-cube units and wrong
here.  This script constrains the 36 promise rows and nothing else, so a SAT model is a witness for
the posted statement and an UNSAT verdict is the bound it needs.

Usage: gen_onehot.py T s out.cnf [options]
  T        the 36-bit table, as `Nat.testBit T (6 * i + j)` reads it (decimal or 0x...)
  s        the gate bound
  options  --fanintwo   gates may be AND, OR or NOT (the fan-in-two class); default is AND/OR only
           --drop L     comma list of normal-form groups to drop (default: lex); the groups are the
                        ones genmono_tt.py uses: out,pad,pre,padrd,ord,used,inc,lex

Exit codes: 0 wrote the CNF, 2 bad arguments.
Measurement only, like its full-table siblings: it settles the number, and the certificate still
needs the project's own generator (analysis/frontier-engine/, analysis/dom-generator/).
"""
import sys

ROWS = [(1 << i) | (1 << (6 + j)) for i in range(6) for j in range(6)]


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    opts = [a for a in sys.argv[1:] if a.startswith('--')]
    if len(args) != 3:
        print(__doc__.strip().split('Usage:')[1].split('\n')[0], file=sys.stderr)
        return 2
    T = int(args[0], 0)
    s = int(args[1], 0)
    out = args[2]
    fanintwo = '--fanintwo' in opts
    drop = {'lex'}
    for o in opts:
        if o.startswith('--drop='):
            drop |= {d for d in o.split('=', 1)[1].split(',') if d}
    if T < 0 or T >> 36:
        print('table does not fit 36 cells', file=sys.stderr)
        return 2

    n = 12
    R = 1 << n
    A = R + n + s + 2
    # r has bit i (row index) and bit 6 + j (column index) set; the table bit is 6 * i + j
    cell = {r: 6 * ((r & 63).bit_length() - 1) + (((r >> 6) & 63).bit_length() - 1) for r in ROWS}

    def g(r):
        return (T >> cell[r]) & 1 == 1

    def ix(kd, j, a):
        return (kd * (s + 1) + j) * A + a

    def P(v):
        return v + 1

    def Q(v):
        return -(v + 1)

    def L(v, b):
        return P(v) if b else Q(v)

    def bit(r, k):
        return (r >> k) & 1 == 1

    F = []
    # fOp: the gate is and/or/not, and the class decides whether not is allowed at all
    for j in range(s):
        F.append([P(ix(0, j, 0)), P(ix(0, j, 1)), P(ix(0, j, 2)), P(ix(0, j, 3))])
    if not fanintwo:
        for j in range(s):
            F.append([Q(ix(0, j, 3))])
    # fSrcAlo: a gate reads only earlier wires
    for sd in (1, 2):
        for j in range(s):
            F.append([P(ix(sd, j, k)) for k in range(n + j + 1)])
    # fSrcEq: what the two operand wires compute on the promise rows
    for sd in (1, 2):
        for j in range(s):
            for r in ROWS:
                for k in range(n + j + 1):
                    if k < n:
                        F.append([Q(ix(sd, j, k)), L(ix(sd + 3, j, r), bit(r, k))])
                    elif k < n + j:
                        F.append([Q(ix(sd, j, k)), Q(ix(sd + 3, j, r)), P(ix(3, k - n, r))])
                        F.append([Q(ix(sd, j, k)), P(ix(sd + 3, j, r)), Q(ix(3, k - n, r))])
                    else:
                        F.append([Q(ix(sd, j, k)), Q(ix(sd + 3, j, r))])
    # fGate: the gate's value on the promise rows follows its operation
    for j in range(s):
        for r in ROWS:
            o0, o1, o2 = ix(0, j, 0), ix(0, j, 1), ix(0, j, 2)
            w, u1, u2 = ix(3, j, r), ix(4, j, r), ix(5, j, r)
            F += [[Q(o0), Q(w), P(u1)], [Q(o0), Q(w), P(u2)], [Q(o0), P(w), Q(u1), Q(u2)],
                  [Q(o1), P(w), Q(u1)], [Q(o1), P(w), Q(u2)], [Q(o1), Q(w), P(u1), P(u2)],
                  [Q(o2), P(w)], [Q(ix(0, j, 3)), P(w), P(u1)], [Q(ix(0, j, 3)), Q(w), Q(u1)]]
    # fOutAlo / fOutEq: the output wire reads an earlier wire and matches the table on every promise row
    F.append([P(ix(6, 0, k)) for k in range(n + s + 1)])
    for r in ROWS:
        for k in range(n + s + 1):
            if k < n:
                if bit(r, k) != g(r):
                    F.append([Q(ix(6, 0, k))])
            elif k < n + s:
                F.append([Q(ix(6, 0, k)), L(ix(3, k - n, r), g(r))])
            elif g(r):
                F.append([Q(ix(6, 0, k))])
    # normal-form groups, as in genmono_tt.py
    pad = lambda j: ix(7, j, 0)
    if 'out' not in drop:
        F.append([P(ix(6, 0, n + s - 1)), P(pad(s - 1))])
    if 'pad' not in drop:
        for j in range(s):
            F += [[Q(pad(j)), P(ix(0, j, 2))], [Q(pad(j)), P(ix(1, j, n + j))],
                  [Q(pad(j)), P(ix(2, j, n + j))],
                  [P(pad(j)), Q(ix(0, j, 2))], [P(pad(j)), Q(ix(1, j, n + j))],
                  [P(pad(j)), Q(ix(2, j, n + j))]]
    if 'pre' not in drop:
        for j in range(s - 1):
            F.append([Q(pad(j + 1)), P(pad(j))])
    if 'padrd' not in drop:
        for j in range(s):
            for i in range(j):
                F += [[Q(pad(i)), Q(ix(1, j, n + i))], [Q(pad(i)), Q(ix(2, j, n + i))]]
    if 'ord' not in drop:
        for j in range(s):
            for k in range(n + j + 1):
                for l in range(k + 1):
                    F.append([Q(ix(1, j, k)), Q(ix(2, j, l)), P(pad(j))] +
                             ([P(ix(0, j, 3))] if l == k else []))
    if 'used' not in drop:
        for j in range(s - 1):
            F.append([P(ix(1, i, n + j)) for i in range(j + 1, s)] +
                     [P(ix(2, i, n + j)) for i in range(j + 1, s)] + [P(pad(j))])
    for j in range(s):
        for k in range(n + j + 1):
            F.append([Q(ix(0, j, 3)), Q(ix(1, j, k)), P(ix(2, j, k))])
    for j in range(s):
        for i in range(j):
            F.append([Q(ix(0, j, 3)), Q(ix(0, i, 3)), Q(ix(1, j, n + i))])
    if 'inc' in drop:
        for j in range(s):
            for r in ROWS:
                d1, d2, u1, u2 = ix(8, j, r), ix(9, j, r), ix(4, j, r), ix(5, j, r)
                F += [[Q(d1), P(u1)], [Q(d1), Q(u2)], [Q(d2), Q(u1)], [Q(d2), P(u2)]]
            F.append([P(ix(8, j, r)) for r in ROWS] + [P(pad(j))])
            F.append([P(ix(9, j, r)) for r in ROWS] + [P(pad(j))])
    if 'lex' not in drop:
        for j in range(s - 1):
            base = [P(pad(j)), P(ix(1, j + 1, n + j)), P(ix(2, j + 1, n + j))]
            for a in range(n + j + 1):
                for b in range(a):
                    F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, b))] + base)
                for c in range(n + j + 1):
                    for d in range(c):
                        F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)),
                                  Q(ix(2, j, c)), Q(ix(2, j + 1, d))] + base)
                    F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)),
                              Q(ix(2, j, c)), Q(ix(2, j + 1, c)), Q(ix(0, j, 1))] + base)
                    F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)),
                              Q(ix(2, j, c)), Q(ix(2, j + 1, c)), Q(ix(0, j + 1, 0))] + base)
    nv = 10 * (s + 1) * A
    with open(out, 'w') as o:
        o.write(f'p cnf {nv} {len(F)}\n')
        for c in F:
            o.write(' '.join(map(str, c)) + ' 0\n')
    print(f'vars={nv} clauses={len(F)} rows={len(ROWS)} class={"fanintwo" if fanintwo else "monotone"}',
          file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main())
