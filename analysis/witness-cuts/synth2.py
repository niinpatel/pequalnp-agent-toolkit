#!/usr/bin/env python3
"""synth2.py MASK A B C G out.cnf [--no-taps] -- CNF for the witness circuit of a vertex-cover+parity unit.

Wires: 0..7 the graph bits, 8 false, 9 true, gate j -> wire 10+j. Gates are one-hot over
{AND, OR, NOT} with one-hot sources below 10+j (ReadsBack). The output is the last gate (WLOG: the
gates can be topologically sorted). Wires p, q are chosen by the solver and must equal x_A xor x_B
and x_B xor x_C on every cover input.

Atoms here are either Python bools (constants) or DIMACS literals, and `cl` builds a clause from an
atom list: constants drop out, a True constant satisfies the clause, an empty result is UNSAT.
"""
import json, sys

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    mask, A, B, C, G = (int(t) for t in args[:5])
    out = args[5]
    taps = '--no-taps' not in sys.argv
    def argv_opt(name, dflt=None):
        if name in sys.argv:
            return sys.argv[sys.argv.index(name) + 1]
        return dflt
    prefix = []
    for g in (argv_opt('--prefix') or '').split():
        parts = g.split(',')
        prefix.append((parts[0], int(parts[1]), int(parts[2]) if len(parts) > 2 else None))
    fix_p = argv_opt('--p'); fix_p = int(fix_p) if fix_p else None
    fix_q = argv_opt('--q'); fix_q = int(fix_q) if fix_q else None
    edges = [(i, j) for j in range(8) for i in range(j) if (mask >> (j*(j-1)//2+i)) & 1]
    rows = list(range(256))
    cover = {r: all((r>>i)&1 or (r>>j)&1 for i, j in edges) for r in rows}
    par1 = {r: ((r>>A)&1) ^ ((r>>B)&1) for r in rows}
    par2 = {r: ((r>>B)&1) ^ ((r>>C)&1) for r in rows}
    N = 10 + G
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    both = [[nv(), nv(), nv()] for _ in range(G)]          # and, or, not
    src = [[[nv() for _ in range(10+j)] for _ in range(2)] for j in range(G)]
    w = [[nv() for _ in rows] for _ in range(G)]
    u = [[[nv() for _ in rows] for _ in range(2)] for j in range(G)]
    pv = [nv() for _ in range(N)]
    qv = [nv() for _ in range(N)]
    ov = [nv() for _ in range(N)]
    o = 10 + G - 1
    F = []
    def cl(atoms):
        lits = []
        for a in atoms:
            if isinstance(a, bool):
                if a: return
            else:
                lits.append(a)
        F.append(lits)
    for j in range(G):
        a_, o_, n_ = both[j]
        cl([a_, o_, n_]); cl([-a_, -o_]); cl([-a_, -n_]); cl([-o_, -n_])
        for s in range(2):
            cl([src[j][s][k] for k in range(10+j)])
            for k1 in range(10+j):
                for k2 in range(k1+1, 10+j):
                    cl([-src[j][s][k1], -src[j][s][k2]])
    for j, (op, s1, s2) in enumerate(prefix):
        a_ = both[j][0] if op == 'and' else both[j][1] if op == 'or' else both[j][2]
        cl([a_])
        cl([src[j][0][s1]])
        if s2 is not None and op != 'not':
            cl([src[j][1][s2]])
        else:
            cl([src[j][1][s1]])
    if fix_p is not None: cl([pv[fix_p]])
    if fix_q is not None: cl([qv[fix_q]])
    def lit(k, r):
        """atom: True iff wire k reads true on row r"""
        if k < 8: return bool((r >> k) & 1)
        if k == 8: return False
        if k == 9: return True
        return w[k-10][r]
    def neg(a):
        return (not a) if isinstance(a, bool) else -a
    for j in range(G):
        a_, o_, n_ = both[j]
        for r in rows:
            for s in range(2):
                for k in range(10+j):
                    L = lit(k, r)
                    cl([-src[j][s][k], neg(L), u[j][s][r]])   # src and L -> u
                    cl([-src[j][s][k], L, -u[j][s][r]])       # src and not L -> not u
                    cl([-u[j][s][r], -src[j][s][k], L])       # u and src -> L
            u1, u2, wv = u[j][0][r], u[j][1][r], w[j][r]
            cl([-a_, -u1, -u2, wv]); cl([-a_, u1, -wv]); cl([-a_, u2, -wv])
            cl([-o_, -u1, wv]); cl([-o_, -u2, wv]); cl([-o_, u1, u2, -wv])
            cl([-n_, -u1, -wv]); cl([-n_, u1, wv])
    for r in rows:
        for wire in range(N):
            cl([-ov[wire], lit(wire, r) if cover[r] else neg(lit(wire, r))])
    cl(list(ov))
    for k1 in range(N):
        for k2 in range(k1+1, N):
            cl([-ov[k1], -ov[k2]])
    if '--all-used' in sys.argv:
        for j in range(G):
            atoms = [src[j2][a][j] for j2 in range(j+1, G) for a in range(2)] + [ov[10+j], pv[10+j], qv[10+j]]
            cl(atoms)
    skip2 = set()
    if '--no-p' in sys.argv: skip2.add('p')
    if '--no-q' in sys.argv: skip2.add('q')
    if taps:
        for r in rows:
            if not cover[r]: continue
            for wire in range(N):
                if 'p' not in skip2:
                    cl([-pv[wire], lit(wire, r) if par1[r] else neg(lit(wire, r))])
                if 'q' not in skip2:
                    cl([-qv[wire], lit(wire, r) if par2[r] else neg(lit(wire, r))])
        skip = set()
        if '--no-p' in sys.argv: skip.add('p')
        if '--no-q' in sys.argv: skip.add('q')
        for name, arr in (('p', pv), ('q', qv)):
            if name in skip: continue
            cl(list(arr))
            for k1 in range(N):
                for k2 in range(k1+1, N):
                    cl([-arr[k1], -arr[k2]])
    open(out, 'w').write(f'p cnf {cnt[0]} {len(F)}\n' + '\n'.join(' '.join(map(str, c)) + ' 0' for c in F) + '\n')
    print(f'{out}: {cnt[0]} vars, {len(F)} clauses, {len(edges)} edges, {sum(cover.values())} cover rows, taps={taps}')
    json.dump({'mask': mask, 'A': A, 'B': B, 'C': C, 'G': G, 'N': N, 'and': both[0] if False else [b[0] for b in both],
               'or': [b[1] for b in both], 'not': [b[2] for b in both], 'src': src, 'w': w, 'u': u,
               'p': pv, 'q': qv, 'o': ov, 'out': o}, open(out + '.meta.json', 'w'))

main()
