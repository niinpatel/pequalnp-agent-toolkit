#!/usr/bin/env python3
"""side2.py N MASK G out.cnf [--not] -- side-table CNF with the linear (u-variable) source encoding.

Same statement as side.py, but each gate's source value is a `u` variable tied to the selected source
by three clauses per candidate (not one clause per pair), so the CNF grows linearly in the wire count.
"""
import json, sys

def main():
    n, mask, G, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    use_not = '--not' in sys.argv
    ops = ['and', 'or'] + (['not'] if use_not else [])
    rows = []
    for u in range(n):
        for v in range(n):
            x = tuple([1 if i == u else 0 for i in range(n)] + [1 if j == v else 0 for j in range(n)])
            rows.append((x, (mask >> (n*u + v)) & 1))
    M = len(rows)
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    opv = {o: [nv() for _ in range(G)] for o in ops}
    src = [[[nv() for _ in range(2*n+j)] for _ in range(2)] for j in range(G)]
    w = [[nv() for _ in range(M)] for _ in range(G)]
    uv = [[[nv() for _ in range(M)] for _ in range(2)] for _ in range(G)]
    F = []
    def cl(a):
        lits = []
        for t in a:
            if isinstance(t, bool):
                if t: return
            else: lits.append(t)
        F.append(lits)
    for j in range(G):
        cl([opv[o][j] for o in ops])
        for i, o1 in enumerate(ops):
            for o2 in ops[i+1:]:
                cl([-opv[o1][j], -opv[o2][j]])
        for s in range(2):
            cl([src[j][s][k] for k in range(2*n+j)])
            for k1 in range(2*n+j):
                for k2 in range(k1+1, 2*n+j):
                    cl([-src[j][s][k1], -src[j][s][k2]])
    def lit(k, r):
        if k < 2*n: return bool(rows[r][0][k])
        return w[k-2*n][r]
    def neg(a): return (not a) if isinstance(a, bool) else -a
    for j in range(G):
        for r in range(M):
            for s in range(2):
                for k in range(2*n+j):
                    L = lit(k, r)
                    cl([-src[j][s][k], neg(L), uv[j][s][r]])
                    cl([-src[j][s][k], L, -uv[j][s][r]])
                    cl([-uv[j][s][r], -src[j][s][k], L])
            u1, u2, wv = uv[j][0][r], uv[j][1][r], w[j][r]
            cl([-opv['and'][j], -u1, -u2, wv]); cl([-opv['and'][j], u1, -wv]); cl([-opv['and'][j], u2, -wv])
            cl([-opv['or'][j], -u1, wv]); cl([-opv['or'][j], -u2, wv]); cl([-opv['or'][j], u1, u2, -wv])
            if use_not:
                cl([-opv['not'][j], -u1, -wv]); cl([-opv['not'][j], u1, wv])
    for r in range(M):
        cl([w[G-1][r] if rows[r][1] else -w[G-1][r]])
    open(out, 'w').write(f'p cnf {cnt[0]} {len(F)}\n' + '\n'.join(' '.join(map(str, c)) + ' 0' for c in F) + '\n')
    json.dump({'n': n, 'mask': mask, 'G': G, 'N': 2*n+G, 'op': opv, 'src': src, 'w': w, 'uv': uv,
               'rows': rows, 'out': 2*n+G-1}, open(out + '.meta.json', 'w'))
    print(f'{out}: {cnt[0]} vars, {len(F)} clauses, {sum(t for _, t in rows)} ones, G={G}')

main()
