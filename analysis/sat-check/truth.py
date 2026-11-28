#!/usr/bin/env python3
"""Ground truth: is there a circuit of the posted size?
Uses the operator's scratch/tools/gentt.py CNF (rows restricted to the step's promise inputs) + cadical.
Usage: truth.py <name> <timeout_s>.  Decodes a SAT model and re-checks it with the Lean semantics."""
import sys, os, subprocess, time, json
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import SCRATCH, CADICAL as CAD
T = SCRATCH + '/tools'
OUT = os.path.dirname(os.path.abspath(__file__))

def rep(nl, nr, f):  # one-each promise: left wire u, right wire nl+v
    rows, tt = [], 0
    for u in range(nl):
        for v in range(nr):
            r = (1 << u) | (1 << (nl + v)); rows.append(r)
            if f(u, v): tt |= 1 << r
    return nl + nr, rows, tt

def twolit(n, mask):  # inputs with points i, j on (i = j allowed)
    rows, tt = set(), 0
    for i in range(n):
        for j in range(n):
            r = (1 << i) | (1 << j); rows.add(r)
            if (mask >> (n * min(i, j) + max(i, j))) & 1: tt |= 1 << r
    return n, sorted(rows), tt

def full(n, f):
    tt = sum(1 << r for r in range(1 << n) if f([(r >> k) & 1 for k in range(n)]))
    return n, list(range(1 << n)), tt

E11031 = [(0,4),(1,5),(0,6),(1,6),(2,6),(0,7),(3,7),(4,7),(2,8),(3,8),(5,8),(7,8)]
STEPS = {  # name: (builder, size bound, mono?)
    '20482': (lambda: rep(3, 5, lambda u, v: (1242 >> (5*u+v)) & 1), 7, True),
    '20490': (lambda: rep(3, 5, lambda u, v: (1278 >> (5*u+v)) & 1), 8, True),
    '21008': (lambda: rep(4, 5, lambda u, v: (36279 >> (5*u+v)) & 1), 8, True),
    '22211': (lambda: rep(4, 6, lambda u, v: (849389 >> (6*u+v)) & 1), 12, True),
    '22162': (lambda: rep(4, 6, lambda u, v: (841068 >> (6*u+v)) & 1), 12, True),
    '19174': (lambda: rep(5, 5, lambda u, v: u + v <= 4), 8, True),
    '20555': (lambda: rep(5, 5, lambda u, v: (7879121 >> (5*u+v)) & 1), 9, False),
    '20808': (lambda: rep(4, 4, lambda u, v: (13279 >> (4*u+v)) & 1), 5, False),
    '23380': (lambda: twolit(6, 101303), 7, False),
    '20357': (lambda: rep(8, 8, lambda u, v: (15123525816772544370 >> (8*u+v)) & 1), 28, True),
    '20201': (lambda: rep(8, 8, lambda u, v: (10692751789718129190 >> (8*u+v)) & 1), 24, True),
    '11031': (lambda: full(9, lambda x: any(x[a] and x[b] for a, b in E11031)), 15, False),
}
name, to = sys.argv[1], int(sys.argv[2])
sz = int(sys.argv[3]) if len(sys.argv) > 3 else None
build, s, mono = STEPS[name]; s = sz or s
n, rows, tt = build()
EXTRA = os.environ.get('CAD_OPTS', '').split(); TAG = os.environ.get('TAG', '')
cnf = f'{OUT}/{name}-s{s}{TAG}.cnf'
env = dict(os.environ, ROWS=','.join(map(str, rows)))
subprocess.run([sys.executable, '-I', T + '/gentt.py', str(n), str(s), hex(tt), cnf, 'mono' if mono else ''],
               check=True, env=env, stderr=subprocess.DEVNULL)
t0 = time.time()
p = subprocess.run(['timeout', str(to), CAD, '-q'] + EXTRA + [cnf], capture_output=True, text=True)
dt = time.time() - t0; os.unlink(cnf)
res = {20: 'UNSAT', 10: 'SAT'}.get(p.returncode, f'TIMEOUT(rc{p.returncode})')
check = ''
if p.returncode == 10:
    tv = set(int(x) for l in p.stdout.split('\n') if l.startswith('v') for x in l.split()[1:] if int(x) > 0)
    R = 1 << n; A = R + n + s + 2
    on = lambda kd, j, a: ((kd * (s + 1) + j) * A + a + 1) in tv
    gates = []
    for j in range(s):
        op = [k for k in range(4) if on(0, j, k)]
        a = [k for k in range(n + j + 1) if on(1, j, k)]; b = [k for k in range(n + j + 1) if on(2, j, k)]
        gates.append((op, a, b))
    outw = [k for k in range(n + s + 1) if on(6, 0, k)]
    def ev(r):
        w = [(r >> k) & 1 for k in range(n)]
        for op, a, b in gates:
            if 2 in op: w.append(1)            # padding gate: constant (AND of nothing)
            elif 3 in op: w.append(1 - w[a[0]])
            elif 0 in op: w.append(w[a[0]] & w[b[0]])
            else: w.append(w[a[0]] | w[b[0]])
        return w[outw[0]] if outw[0] < len(w) else 0
    bad = [r for r in rows if ev(r) != (tt >> r) & 1]
    real = [g for g in gates if 2 not in g[0]]
    check = f'recheck {"OK" if not bad else "FAIL " + str(len(bad))}; real gates {len(real)}'
    json.dump({'n': n, 'gates': gates, 'out': outw}, open(f'{OUT}/{name}-s{s}{TAG}.json', 'w'))
print(f'{name}{TAG} s={s} {"mono" if mono else "not"} rows={len(rows)}: {res} {dt:.1f}s {check}', flush=True)
