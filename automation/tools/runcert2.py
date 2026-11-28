#!/usr/bin/env python3
"""runcert2: like runcert.py, but the symmetry group is the whole stabiliser of y among ROW permutations
(any bit map pi with actL pi m = m and actL pi y = y is accepted by the Lean symOK; a step of the search
commutes with it).  Canonical form: columns ordered by (|w&y|, |w&~y|) (ties tried exhaustively when small),
rows sorted by pattern inside the y=1 and y=0 classes.  G (output) = the distinct permutations used by hints.
Root states are stored as they are (no hint needed).  SYMGENS argument is ignored.
Original doc: Certificate generator for the NatRun frontier search (framework copied from merged L_meta_8672:
stepOK / via / next / rootOK / hfind / lb_cert), with an input-permutation symmetry group.
Usage: runcert.py n TT cap SYMGENS out.json
  TT    : truth table (python expr), bit index = sum 2^i over true inputs i
  cap   : prove no AND/OR/NOT fan-in-2 circuit with <= cap gates (lower bound cap+1)
  SYMGENS: input permutations preserving f, e.g. '1,0,2,3,4,5;1,2,0,3,4,5;0,1,2,3,5,4' or '-'
Rows = all 2^n in index order (L_ = [0..2^n-1])."""
import sys, json, itertools
sys.setrecursionlimit(1000000)
n = int(sys.argv[1]); TT = int(eval(sys.argv[2])); cap = int(sys.argv[3]); gens = sys.argv[4]; out = sys.argv[5]
R = 1 << n; L = R; m = (1 << L) - 1
y = TT
xs = [sum(1 << r for r in range(R) if (r >> i) & 1) for i in range(n)]
pD = []
for d in range(1, L):
    Rm = 0
    for i in range(L - d):
        if ((y >> i) ^ (y >> (i + d))) & 1: Rm |= 1 << i
    if Rm: pD.append((d, Rm))
pM = [(q, y) for q in range(L) if not (y >> q) & 1]
import os
MAXST = int(os.environ.get('MAXST', '0'))
if os.environ.get('PDPOW'): pD = [(d, r) for d, r in pD if d & (d - 1) == 0]
if os.environ.get('PMMAX'):  # keep only maximal false points (the strongest monotone checks)
    F = [q for q, _ in pM]
    pM = [(q, y) for q in F if not any(q2 != q and q2 & q == q for q2 in F)]
def actL(pi, w): return sum(((w >> p) & 1) << k for k, p in enumerate(pi))
ONES = [r for r in range(L) if (y >> r) & 1]; ZEROS = [r for r in range(L) if not (y >> r) & 1]
G = []; GI = {}
def popc(x): return bin(x).count('1')
NY = m & ~y
def canon_perm(ws):
    cs = sorted(set(ws))
    sig = {w: (popc(w & y), popc(w & NY)) for w in cs}
    for _ in range(2):
        sig = {w: (sig[w], tuple(sorted((sig[v], popc(w & v & y), popc(w & v & NY)) for v in cs if v != w))) for w in cs}
    cols = sorted(cs, key=lambda w: (sig[w], w))
    groups = []
    for w in cols:
        if groups and groups[-1][0] == sig[w]: groups[-1][1].append(w)
        else: groups.append((sig[w], [w]))
    tot = 1
    for _, g in groups:
        for q in range(2, len(g) + 1): tot *= q
    orders = [[]]
    for _, g in groups:
        perms = list(itertools.permutations(g)) if tot <= 120 else [tuple(g)]
        orders = [o + list(p) for o in orders for p in perms]
    best = None
    for co in orders:
        pat = lambda r: tuple((c >> r) & 1 for c in co)
        pi = [0] * L
        for cls in (ONES, ZEROS):
            rs = sorted(cls, key=lambda r: (pat(r), r), reverse=True)
            for pos, r in zip(cls, rs): pi[pos] = r
        k = tuple(sorted(actL(pi, w) for w in ws))
        if best is None or k < best[0]: best = (k, pi)
    return best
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
    for d, Rm in pD:
        if Rm & accD(d, ws) != Rm: return False
    if len(ws) == t + 1:
        for q, P in pM:
            if P & accM(q, ws) != P: return False
    return True
def idxOf(ws, a): return ws.index(a)
def succs(es, slack):  # yields (tag, ys) in the order of Lean `next`
    for a in es:
        ra = list(es); ra.remove(a)
        if slack >= 1:
            for neg in (False, True):
                w = a ^ m if neg else a
                yield 4 * idxOf(es, a) + 2 * neg + 0, [w] + ra
                if slack >= 2: yield 4 * idxOf(es, a) + 2 * neg + 1, [w, a] + ra
        for b in ra:
            if a <= b:
                r = list(ra); r.remove(b)
                j = idxOf(es, b)
                for conj in (False, True):
                    w = (a & b) if conj else (a | b)
                    base = 48 + 8 * (j * (j + 1) // 2 + idxOf(es, a)) + 4 * conj
                    yield base, [w] + r
                    if slack >= 1:
                        yield base + 2, [w, a] + r; yield base + 1, [w, b] + r
                    if slack >= 2: yield base + 3, [w, a, b] + r
T = {}  # key -> hints dict tag -> j
order = []
def key(t, ws): return (t,) + tuple(sorted(ws))
def canon(t, ws):
    k0 = key(t, ws)
    k, pi = canon_perm(ws)
    k = (t,) + k
    if k == k0: return k0, None
    tp = tuple(pi)
    if tp not in GI: GI[tp] = len(G); G.append(list(tp))
    return k, GI[tp]
stack = []
def visit(k):
    # iterative DFS
    todo = [k]
    while todo:
        k = todo.pop()
        if k in T: continue
        t = k[0]; es = list(k[1:])
        if t == 0: raise SystemExit('REACHED goal: circuit exists ' + str(k))
        T[k] = {}
        if MAXST and len(T) > MAXST: raise SystemExit('TOOBIG states > %d' % MAXST)
        slack = max(0, (t - 1) + 2 - len(es))
        for tag, ys in succs(es, slack):
            if not via(t - 1, ys): continue
            kk = key(t - 1, ys)
            if kk in T: continue
            c, j = canon(t - 1, ys)
            if j is None:
                todo.append(kk)
            else:
                # stored up to symmetry j; hint must be consistent per tag
                prev = T[k].get(tag)
                if prev is not None and prev != j:
                    # successor with same tag but different symmetry: store it directly instead
                    todo.append(kk); continue
                T[k][tag] = j
                todo.append(c)
roots = []
for k in range(len(xs) + 1):
    for zs in itertools.combinations(range(len(xs)), k):
        ws = [xs[i] for i in zs]
        if ws and via(cap, ws):
            visit(key(cap, ws))
# verify closure exactly as Lean stepOK would
def mem(k): return k in T
for k, h in T.items():
    t = k[0]; es = list(k[1:]); slack = max(0, (t - 1) + 2 - len(es))
    for tag, ys in succs(es, slack):
        if not via(t - 1, ys): continue
        if mem(key(t - 1, ys)): continue
        j = h.get(tag)
        assert j is not None and mem(key(t - 1, [actL(G[j], w) for w in ys])), ('closure fail', k, tag)
for k in range(len(xs) + 1):
    for zs in itertools.combinations(range(len(xs)), k):
        ws = [xs[i] for i in zs]
        if not via(cap, ws): continue
        assert mem(key(cap, ws)) or any(mem(key(cap, [actL(pi, w) for w in ws])) for pi in G), 'root fail'
print('states', len(T), 'G', len(G), 'hints', sum(len(h) for h in T.values()))
for pi in G: assert actL(pi, m) == m and actL(pi, y) == y and sorted(pi) == list(range(L))
json.dump(dict(n=n, TT=TT, m=m, y=y, xs=xs, pD=pD, pM=pM, cap=cap, G=G,
               T=[[list(k), sorted(h.items())] for k, h in sorted(T.items())]), open(out, 'w'))
