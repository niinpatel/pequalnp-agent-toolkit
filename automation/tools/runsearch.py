#!/usr/bin/env python3
"""Mirror of L_meta_8672's NatRun certificate search (stepOK/via/next/rootOK), G = [] (no symmetry).
Usage: runsearch.py n TT cap [rows]   (rows: comma list of table indices, default all 2^n)
Prints the number of failing states; writes cert.json (states, pD, pM, xs, y, m, rows)."""
import sys, json, itertools
sys.setrecursionlimit(100000)
n = int(sys.argv[1]); TT = int(eval(sys.argv[2])); cap = int(sys.argv[3])
rows = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else list(range(1 << n))
L = len(rows); m = (1 << L) - 1
enc = lambda fn: sum(1 << j for j, r in enumerate(rows) if fn(r))
y = enc(lambda r: (TT >> r) & 1)
xs = [enc(lambda r, i=i: (r >> i) & 1) for i in range(n)]
pD = []
for d in range(1, L):
    R = 0
    for i in range(L - d):
        if ((y >> i) ^ (y >> (i + d))) & 1: R |= 1 << i
    if R: pD.append((d, R))
pM = [(q, y) for q in range(L) if not (y >> q) & 1]
def accD(d, ws):
    a = 0
    for w in ws: a |= w ^ (w >> d)
    return a
def accM(q, ws):
    a = 0
    for w in ws:
        if not (w >> q) & 1: a |= w
    return a
def via(t, ws):
    if len(ws) > t + 1: return False
    if t == 0 and list(ws) != [y]: return False
    for d, R in pD:
        if R & accD(d, ws) != R: return False
    if len(ws) == t + 1:
        for q, P in pM:
            if P & accM(q, ws) != P: return False
    return True
def succs(es, slack):
    es = list(es)
    for a in es:
        ra = list(es); ra.remove(a)
        if slack >= 1:
            for neg in (False, True):
                w = a ^ m if neg else a
                yield [w] + ra
                if slack >= 2: yield [w, a] + ra
        for b in ra:
            if a <= b:
                r = list(ra); r.remove(b)
                for conj in (False, True):
                    w = (a & b) if conj else (a | b)
                    yield [w] + r
                    if slack >= 1:
                        yield [w, a] + r; yield [w, b] + r
                    if slack >= 2: yield [w, a, b] + r
T = set()
def visit(t, ws):
    key = (t,) + tuple(sorted(ws))
    if key in T: return
    if t == 0: raise SystemExit('REACHED goal: circuit exists ' + str(key))
    T.add(key)
    slack = max(0, (t - 1) + 2 - len(ws))
    for ys in succs(key[1:], slack):
        if via(t - 1, ys):
            visit(t - 1, ys)
    if len(T) % 200000 == 0: print('states', len(T), file=sys.stderr, flush=True)
for k in range(len(xs) + 1):
    for zs in itertools.combinations(range(len(xs)), k):
        ws = [xs[i] for i in zs]
        if ws and via(cap, ws): visit(cap, ws)
print('states', len(T))
json.dump(dict(n=n, rows=rows, m=m, y=y, xs=xs, pD=pD, pM=pM, cap=cap, T=sorted(T)), open('cert.json', 'w'))
