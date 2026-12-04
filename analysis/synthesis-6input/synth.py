#!/usr/bin/env python3
"""Exact synthesis of an AND/OR/NOT fan-in-2 circuit for a 6-input truth table, via SAT."""
import sys, json, itertools
import os
T = 18383428765057216224
N = 6
ROWS = 1 << N
f = [(T >> r) & 1 for r in range(ROWS)]

S = int(sys.argv[1]) if len(sys.argv) > 1 else 11
from pysat.solvers import Cadical153, Glucose4, Minisat22
SOLVER = os.environ.get('SOLVER', 'cadical153')
PHASE = os.environ.get('PHASE', 'false')
OUT = os.environ.get('OUT', '/dev/stdout')
ROUNDS = int(os.environ.get('ROUNDS', '0'))

# value var for wire w on row r: w in 0..N-1 inputs, then 6+j for gate j
def V(w, r):  # 1-based
    return 1 + w * ROWS + r

# selectors
base = (N + S) * ROWS
def sel(off):  # returns a fresh index
    return base + off

cnt = 0
def new():
    global cnt
    cnt += 1
    return base + cnt
# per gate: type vars t_and, t_or, t_not ; p one-hot over wires < N+j ; q one-hot
typ, P, Q = [], [], []
for j in range(S):
    t = (new(), new(), new())
    typ.append(t)
    P.append([(w, new()) for w in range(N + j)])
    Q.append([(w, new()) for w in range(N + j)])
nvars = base + cnt

cls = []
def add(c):
    cls.append(c)

# exactly one type per gate
for j in range(S):
    t = typ[j]
    add([t[0], t[1], t[2]])
    add([-t[0], -t[1]]); add([-t[0], -t[2]]); add([-t[1], -t[2]])
# exactly one p and one q per gate
for j in range(S):
    for lst in (P[j], Q[j]):
        add([v for (_, v) in lst])
        for (a, va), (b, vb) in itertools.combinations(lst, 2):
            add([-va, -vb])

# input values fixed
for r in range(ROWS):
    for i in range(N):
        add([V(i, r)] if (r >> i) & 1 else [-V(i, r)])
# output = last gate
for r in range(ROWS):
    add([V(N + S - 1, r)] if f[r] else [-V(N + S - 1, r)])

# gate semantics
for j in range(S):
    t_and, t_or, t_not = typ[j]
    outw = N + j
    for r in range(ROWS):
        o = V(outw, r)
        for a, va in P[j]:
            for b, vb in Q[j]:
                A, B = V(a, r), V(b, r)
                # AND: o = A and B
                pre = [-t_and, -va, -vb]
                add(pre + [-o, A]); add(pre + [-o, B]); add(pre + [o, -A, -B])
                # OR: o = A or B
                pre = [-t_or, -va, -vb]
                add(pre + [o, -A]); add(pre + [o, -B]); add(pre + [-o, A, B])
        # NOT: reads a = first input only; p selects it, q irrelevant -> only use p
        for a, va in P[j]:
            A = V(a, r)
            add([-t_not, -va, -o, -A]); add([-t_not, -va, o, A])

sys.stderr.write("vars=%d clauses=%d s=%d\n" % (nvars, len(cls), S))
sys.stderr.flush()
Klass = {'cadical153': Cadical153, 'glucose4': Glucose4, 'minisat22': Minisat22}[SOLVER]
s = Klass(bootstrap_with=cls)
if PHASE == 'false':
    s.set_phases([-v for v in range(1, nvars + 1)])
elif PHASE == 'random':
    import random
    random.seed(7)
    s.set_phases([v if random.random() < 0.5 else -v for v in range(1, nvars + 1)])
# ROUNDS: incremental retry with a randomised phase per round

ok = s.solve()
sys.stderr.write("solve=%s\n" % ok)
if not ok and ROUNDS:
    s.delete()
    import random
    for rd in range(ROUNDS):
        s = Klass(bootstrap_with=cls)
        rng = random.Random(rd * 991 + 17)
        s.set_phases([v if rng.random() < 0.5 else -v for v in range(1, nvars + 1)])
        ok = s.solve()
        sys.stderr.write("round %d solve=%s\n" % (rd, ok))
        sys.stderr.flush()
        if ok: break
if ok:
    m = s.get_model()
    val = set(v for v in m if v > 0)
    gates = []
    for j in range(S):
        t = typ[j]
        kind = 'and' if t[0] in val else ('or' if t[1] in val else 'not')
        p = [w for (w, v) in P[j] if v in val][0]
        q = [w for (w, v) in Q[j] if v in val][0]
        gates.append((kind, p, q))
    open(OUT, "w").write(json.dumps(gates))
    print(json.dumps(gates))
else:
    print("UNSAT")
