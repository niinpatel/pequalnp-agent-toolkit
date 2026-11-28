#!/usr/bin/env python3
"""t2calc.py: best monotone gate counts for T2 on m inputs from known designs (no search), to compare with the
desk's held crown sizes (crown_n <= n + T2(n): z_i = x_i OR y_i, then 'at least two z on').
Designs, applied recursively:
  chain      T(m) = 3m-5, S(m) = 3m-4 (S = OR and T2 together)
  grid       cells in an r x c array (rows/cols nonempty) plus L lone elements counted as extra rows:
             T = (g-r) + (g-c) + T(r+L) + T(c) + 1   [g = m-L grid cells]
  multipart  Krapivin-Przybocki-Subercaseaux (arXiv 2603.28954, Thm 6): inputs on edges of a p-partite graph,
             vertex ORs, S per part, T3 over the part ORs, final OR of the part T2s and T3.
Exact small values (SAT, this directory) override: T(2..5) = 1, 4, 7, 10."""
import itertools, functools, sys
EX_T = {1: 0, 2: 1, 3: 4, 4: 7, 5: 10}
for a in sys.argv[1:]:  # what-if overrides, e.g. 6=12 7=15
    k, v = a.split('='); EX_T[int(k)] = int(v)
@functools.lru_cache(None)
def T(m):
    if m in EX_T: return EX_T[m]
    best = 3 * m - 5
    for L in range(0, m):
        g = m - L
        for r in range(2, g + 1):
            for c in range(r if L == 0 else 1, g + 1):
                if c < 1 or r * c < g or g < max(r, c): continue
                if r + L >= m or c >= m: continue
                best = min(best, (g - r) + (g - c) + T(r + L) + T(c) + 1)
    return best
@functools.lru_cache(None)
def S(m):  # OR and T2 of m wires
    if m == 1: return 0
    best = 3 * m - 4
    for r in range(2, m):  # grid S: T via grid plus the r-1 ORs joining the row ORs
        for c in range(1, m):
            if r * c >= m and m >= max(r, c) and c < m:
                best = min(best, (m - r) + (m - c) + T(r) + T(c) + 1 + (r - 1))
    return best
@functools.lru_cache(None)
def T3(p):  # at least 3 of p: chain keeping OR, T2, T3 (T3(3) = 2, T3(4) = 7 by hand, chain 5p-11 beyond)
    if p < 3: return None
    if p == 3: return 2
    if p == 4: return 7  # (ab)(c|d) | (cd)(a|b)
    return 5 * p - 11  # chain keeping OR, T2, T3
def multipart(m):
    """parts sizes q_1..q_p (p >= 3); edges = pairs of vertices in different parts; use m of them,
    choosing vertex degrees to cover; cost = sum(deg-1) over used vertices + sum S(q_k) + T3(p) + (#parts with q>=2)."""
    best = None
    for p in range(3, 8):
        for qs in itertools.combinations_with_replacement(range(1, 6), p):
            V = sum(qs); E = (V * V - sum(q * q for q in qs)) // 2
            if E < m: continue
            # all V vertices must be used (else drop them: covered by smaller qs); cost of vertex ORs = 2m - V
            if 2 * m < V: continue
            c = (2 * m - V) + sum(S(q) for q in qs) + T3(p) + sum(1 for q in qs if q >= 2)
            if best is None or c < best[0]: best = (c, qs)
    return best
held = {7: 22, 8: 25, 9: 29, 10: 33, 11: 37, 12: 40, 13: 44, 15: 51, 16: 54, 17: 58}  # posted bounds (held - 1)
print(' n  target T2<=  grid/chain T2  multipart T2 (parts)')
for n in sorted(held):
    need = held[n] - n; mp = multipart(n)
    print(f'{n:2d}  {need:9d}  {T(n):13d}  {mp[0]:5d} {mp[1]}')
