#!/usr/bin/env python3
"""cover3.py <hexrows> [secs] -- exact rectangle cover of a 0/1 matrix minimising the shared-union cost.

Candidates: every (A, common(A)) for |A| <= 3, plus the closures (all rows that contain common(A)).
Selection: randomised greedy (gain per marginal cost) + deletion + merge, keeping the cover exact.
Cost: unions(rows) + unions(cols) + #rect + (#rect - 1), a union costing |U| - |largest built subset|.
"""
import random, sys, time

def load(path):
    rows = [int(x, 16) for x in open(path).read().replace(',', ' ').split()]
    n = len(rows)
    M = [[(rows[i] >> j) & 1 for j in range(n)] for i in range(n)]
    return n, M

def cands(n, M, maxsz=3):
    rs = [frozenset(j for j in range(n) if M[i][j]) for i in range(n)]
    out = {}
    idx = list(range(n))
    for k in range(1, maxsz + 1):
        from itertools import combinations
        for A in combinations(idx, k):
            B = frozenset.intersection(*[rs[i] for i in A])
            if not B: continue
            Aclosed = frozenset(i for i in range(n) if B <= rs[i])
            for AA in (frozenset(A), Aclosed):
                out[(AA, B)] = True
    return list(out)

def union_cost(groups, n):
    built = [frozenset([x]) for x in range(n)]
    cost = 0
    for U in sorted({frozenset(g) for g in groups if len(g) > 1}, key=len):
        inner = max((b for b in built if b <= U), key=len, default=frozenset())
        cost += len(U) - len(inner); built.append(U)
    return cost

def cost(sel, n):
    if not sel: return 0
    return (union_cost([A for A, B in sel], n) + union_cost([B for A, B in sel], n)
            + 2 * len(sel) - 1)

def cover(n, M, cand, rng, noise):
    target = {(i, j) for i in range(n) for j in range(n) if M[i][j]}
    left = set(target); sel = []; cov = {}
    while left:
        best, bs = None, -1e18
        for A, B in cand:
            gain = 0
            for i in A:
                for j in B:
                    if (i, j) in left: gain += 1
            if gain == 0: continue
            c = (len(A) - 1) + (len(B) - 1) + 2
            sc = gain / c + noise * rng.random()
            if sc > bs: bs, best = sc, (A, B)
        if best is None: break
        sel.append(best)
        for i in best[0]:
            for j in best[1]:
                left.discard((i, j))
    return sel

def exact(n, M, sel):
    cov = set()
    for A, B in sel:
        for i in A:
            for j in B: cov.add((i, j))
    return cov == {(i, j) for i in range(n) for j in range(n) if M[i][j]}

def improve(n, M, sel):
    target = {(i, j) for i in range(n) for j in range(n) if M[i][j]}
    changed = True
    while changed:
        changed = False
        cur = cost(sel, n)
        # deletion
        for k in range(len(sel)):
            cand = sel[:k] + sel[k+1:]
            if exact(n, M, cand) and cost(cand, n) < cur:
                sel, changed = cand, True; break
        if changed: continue
        # extend a rectangle's rows (cheaper than a new rectangle is not guaranteed, but try)
        for k in range(len(sel)):
            A, B = sel[k]
            for i in range(n):
                if i in A: continue
                if all(M[i][j] for j in B):
                    cand = sel[:k] + [(A | {i}, B)] + sel[k+1:]
                    if cost(cand, n) < cur and exact(n, M, cand):
                        sel, changed = cand, True; break
            if changed: break
        if changed: continue
        # merge two rectangles sharing one side
        for x in range(len(sel)):
            for y in range(x + 1, len(sel)):
                (A1, B1), (A2, B2) = sel[x], sel[y]
                for (P1, Q1), (P2, Q2) in (((A1, B1), (A2, B2)), ((B1, A1), (B2, A2))):
                    if P1 == P2 and Q1 != Q2:
                        U = Q1 | Q2
                        if all((i, j) in target for i in P1 for j in U):
                            new = (P1, U) if (P1, Q1) == (A1, B1) else (U, P1)
                            cand = sel[:x] + sel[x+1:y] + sel[y+1:] + [new]
                            if cost(cand, n) < cur and exact(n, M, cand):
                                sel, changed = cand, True; break
                if changed: break
            if changed: break
    return sel

if __name__ == '__main__':
    n, M = load(sys.argv[1])
    secs = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    t0 = time.time()
    C = cands(n, M)
    print(f'{n}x{n}, ones {sum(sum(r) for r in M)}, candidates {len(C)}')
    best = None
    seed = 0
    while time.time() - t0 < secs:
        rng = random.Random(seed); seed += 1
        sel = cover(n, M, C, rng, noise=0.4 * (seed % 4))
        if not exact(n, M, sel): continue
        sel = improve(n, M, sel)
        c = cost(sel, n)
        if best is None or c < best[0]:
            best = (c, sel)
            print(f'  seed {seed}: cost {c}, {len(sel)} rectangles, {time.time()-t0:.0f}s', flush=True)
    if best:
        print('BEST', best[0], 'rectangles', len(best[1]), '| target 170')
        for A, B in best[1]: print('  A', sorted(A), 'B', sorted(B))
