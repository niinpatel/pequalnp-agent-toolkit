#!/usr/bin/env python3
"""Pure gate-elimination lower bound for n-input truth tables (functions keep n inputs; fixing input
p to b replaces the table by T(x with bit p = b)).  Rules (merged prior art, L_meta_8672):
 dep: k essential inputs -> size >= k-1 ; one_gate_at: +1 for (p,b) with f|p=b nonconstant ;
 gate_elim_at: +2 + min_b, both restrictions nonconstant.  Usage: gebound.py n TT"""
import sys
from functools import lru_cache
n = int(sys.argv[1]); TT = int(eval(sys.argv[2])); R = 1 << n; FULL = (1 << R) - 1
def fix(T, p, b):
    out = 0
    for r in range(R):
        q = (r | (1 << p)) if b else (r & ~(1 << p))
        if (T >> q) & 1: out |= 1 << r
    return out
def ess(T): return [p for p in range(n) if fix(T, p, 0) != fix(T, p, 1)]
def const(T): return T == 0 or T == FULL
@lru_cache(None)
def GE(T):
    if const(T): return 0, ('const',)
    E = ess(T); best = (len(E) - 1, ('dep',))
    for p in E:
        r0, r1 = fix(T, p, 0), fix(T, p, 1)
        for b, rb in ((0, r0), (1, r1)):
            if not const(rb):
                v = 1 + GE(rb)[0]
                if v > best[0]: best = (v, ('one', p, b))
        if not const(r0) and not const(r1):
            v = 2 + min(GE(r0)[0], GE(r1)[0])
            if v > best[0]: best = (v, ('two', p))
    return best
v = GE(TT); print('GE bound', v)
