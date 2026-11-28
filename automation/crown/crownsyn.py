#!/usr/bin/env python3
"""crownsyn.py n s timeout: is there a monotone (AND/OR, fan-in 2) circuit of at most s gates representing the n x n
crown (u ~ v iff u != v) on the n^2 inputs with exactly one left and one right wire on?  Wires 0..n-1 left,
n..2n-1 right (the desk's layout).  CNF from gentt.py (mono, rows restricted via ROWS).  On SAT decodes, re-checks
on all n^2 rows, writes crown-n<n>-s<s>.json.  Any circuit shape, not only the z_i = x_i OR y_i design."""
import sys, os, subprocess, json, time
n, s, to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
W = os.path.dirname(os.path.abspath(__file__)); import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import SCRATCH, CADICAL as CAD
T = SCRATCH + '/tools'
N = 2 * n
rows = {(1 << u) | (1 << (n + v)): int(u != v) for u in range(n) for v in range(n)}
TT = sum(1 << r for r, b in rows.items() if b)
tag = f'{W}/crown-n{n}-s{s}'
env = dict(os.environ, ROWS=','.join(map(str, sorted(rows))))
subprocess.run([sys.executable, T + '/gentt.py', str(N), str(s), str(TT), tag + '.cnf', 'mono'], check=True, stderr=subprocess.DEVNULL, env=env)
t0 = time.time()
p = subprocess.run(['timeout', str(to), CAD, '-q', tag + '.cnf'], capture_output=True, text=True)
dt = time.time() - t0
os.unlink(tag + '.cnf')
if p.returncode == 20: print(f'crown n={n} s={s} UNSAT {dt:.0f}s'); sys.exit()
if p.returncode != 10: print(f'crown n={n} s={s} TIMEOUT/rc{p.returncode} {dt:.0f}s'); sys.exit()
tv = set(int(x) for l in p.stdout.split('\n') if l.startswith('v') for x in l.split()[1:] if int(x) > 0)
A = (1 << N) + N + s + 2
ix = lambda kd, j, a: (kd * (s + 1) + j) * A + a
on = lambda v: (v + 1) in tv
gates = []
for j in range(s):
    op = [o for o in range(4) if on(ix(0, j, o))]
    a = [k for k in range(N + j + 1) if on(ix(1, j, k))]; b = [k for k in range(N + j + 1) if on(ix(2, j, k))]
    gates.append((op[0], a[0], b[0]))
out = [k for k in range(N + s + 1) if on(ix(6, 0, k))][0]
def ev(x):
    w = [(x >> i) & 1 for i in range(N)]
    for op, a, b in gates:
        w.append((w[a] & w[b]) if op == 0 else (w[a] | w[b]) if op == 1 else w[a])
    return w[out]
assert all(op != 3 for op, _, _ in gates)
assert all(ev(r) == b for r, b in rows.items()), 'decoded circuit is wrong'
real = sum(1 for g in gates if g[0] in (0, 1))
json.dump({'n': n, 's': s, 'gates': gates, 'out': out, 'real_gates': real}, open(tag + '.json', 'w'))
print(f'crown n={n} s={s} SAT {dt:.0f}s real_gates={real} (checked on all {n*n} one-each inputs)')
