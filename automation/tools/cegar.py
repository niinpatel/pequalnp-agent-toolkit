#!/usr/bin/env python3
"""CEGAR row selection for gentt.py: find a small row list R such that the AND/OR/NOT (or mono)
encoding with s gates is UNSAT on R.  Usage: cegar.py n s TT [mono] [initrows]
Prints final row list; on a circuit that works on all rows prints it (statement false)."""
import sys, os, subprocess
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import PYLIB
sys.path.insert(0, PYLIB)
from pysat.formula import CNF
from pysat.solvers import Solver
n, s, TT = int(sys.argv[1]), int(sys.argv[2]), int(eval(sys.argv[3]))
mode = sys.argv[4] if len(sys.argv) > 4 else ''
R = 1 << n; A = R + n + s + 2
g = lambda r: (TT >> r) & 1
rows = sorted(set(int(x) for x in sys.argv[5].split(','))) if len(sys.argv) > 5 else [0, R - 1]
here = os.path.dirname(os.path.abspath(__file__))
def ix(kd, j, a): return (kd * (s + 1) + j) * A + a
while True:
    env = dict(os.environ, ROWS=','.join(map(str, rows)))
    subprocess.run([sys.executable, os.path.join(here, 'gentt.py'), str(n), str(s), str(TT), 'cg.cnf', mode], env=env, check=True, stderr=subprocess.DEVNULL)
    with Solver(name='cadical153', bootstrap_with=CNF(from_file='cg.cnf').clauses) as S:
        if not S.solve():
            print('UNSAT rows', len(rows), ','.join(map(str, rows))); break
        val = set(x for x in S.get_model() if x > 0)
    T = lambda kd, j, a: ix(kd, j, a) + 1 in val
    gates = []
    for j in range(s):
        op = [t for t in range(4) if T(0, j, t)][0]
        a = [k for k in range(n + j + 1) if T(1, j, k)][0]
        b = [k for k in range(n + j + 1) if T(2, j, k)][0]
        gates.append((op, a, b))
    so = [k for k in range(n + s + 1) if T(6, 0, k)][0]
    bad = []
    for r in range(R):
        w = [(r >> i) & 1 for i in range(n)]
        for j, (op, a, b) in enumerate(gates):
            va = w[a] if a < n + j else 0; vb = w[b] if b < n + j else 0
            w.append([va & vb, va | vb, 1, 1 - va][op])
        out = w[so] if so < n + s else 0
        if out != g(r): bad.append(r)
    if not bad:
        print('CIRCUIT WORKS ON ALL ROWS', gates, 'out', so); break
    rows = sorted(set(rows) | {bad[len(bad) // 2]})
    print(len(rows), 'bad', len(bad), file=sys.stderr, flush=True)
