#!/usr/bin/env python3
"""t2syn.py m s timeout [seed] [sb]: is there a monotone (AND/OR, fan-in 2) circuit of at most s gates for T2 on m inputs
(1 iff at least two inputs are 1)?  CNF from gentt.py in 'mono,rows' mode (weight-1 and weight-2 rows suffice:
a monotone function that is 0 on singletons and 1 on pairs is T2).  On SAT, decodes the circuit, re-checks it on
all 2^m inputs and writes t2-m<m>-s<s>.json.  Prints SAT/UNSAT/TIMEOUT with wall time."""
import sys, os, subprocess, json, time
m, s, to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0  # cadical --seed; 0 = default
SB = len(sys.argv) > 5 and sys.argv[5] == 'sb'  # input symmetry breaking (T2 is symmetric)
W = os.path.dirname(os.path.abspath(__file__))
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import SCRATCH, CADICAL as CAD
T = SCRATCH + '/tools'
R = 1 << m
TT = sum(1 << r for r in range(R) if bin(r).count('1') >= 2)
tag = f'{W}/t2-m{m}-s{s}' + (f'-r{seed}' if seed else '') + ('-sb' if SB else '')
subprocess.run([sys.executable, T + '/gentt.py', str(m), str(s), str(TT), tag + '.cnf', 'mono,rows'], check=True, stderr=subprocess.DEVNULL)
if SB:
    # First-use order of the inputs: input i (i >= 1) is read only if input i-1 is read by an earlier gate, or by the
    # same gate as its first operand (operands are ordered src1 < src2).  Sound for symmetric f: relabel the inputs in
    # order of first read and swap operands where needed (AND/OR commute); every input of T2 is read.
    A0 = R + m + s + 2
    jx = lambda kd, j, a: (kd * (s + 1) + j) * A0 + a + 1
    extra = []
    for i in range(1, m):
        for j in range(s):
            for sd in (1, 2):
                c = [-jx(sd, j, i)] + [jx(t, jp, i - 1) for jp in range(j) for t in (1, 2)]
                if sd == 2: c.append(jx(1, j, i - 1))
                extra.append(c)
    lines = open(tag + '.cnf').read().split('\n', 1); h = lines[0].split()
    with open(tag + '.cnf', 'w') as o:
        o.write(f'p cnf {h[2]} {int(h[3]) + len(extra)}\n'); o.write(lines[1].rstrip('\n') + '\n')
        for c in extra: o.write(' '.join(map(str, c)) + ' 0\n')
t0 = time.time()
p = subprocess.run(['timeout', str(to), CAD, '-q'] + ([f'--seed={seed}'] if seed else []) + [tag + '.cnf'], capture_output=True, text=True)
dt = time.time() - t0
os.unlink(tag + '.cnf')
if p.returncode == 20: print(f'm={m} s={s} UNSAT {dt:.0f}s'); sys.exit()
if p.returncode != 10: print(f'm={m} s={s} TIMEOUT/rc{p.returncode} {dt:.0f}s'); sys.exit()
tv = set(int(x) for l in p.stdout.split('\n') if l.startswith('v') for x in l.split()[1:] if int(x) > 0)
A = R + m + s + 2
ix = lambda kd, j, a: (kd * (s + 1) + j) * A + a
on = lambda v: (v + 1) in tv
gates = []
for j in range(s):
    op = [o for o in range(4) if on(ix(0, j, o))]
    a = [k for k in range(m + j + 1) if on(ix(1, j, k))]; b = [k for k in range(m + j + 1) if on(ix(2, j, k))]
    gates.append((op[0], a[0], b[0]))
out = [k for k in range(m + s + 1) if on(ix(6, 0, k))][0]
real = [j for j, g in enumerate(gates) if g[0] in (0, 1)]
def ev(x):
    w = [(x >> i) & 1 for i in range(m)]
    for op, a, b in gates:
        w.append((w[a] & w[b]) if op == 0 else (w[a] | w[b]) if op == 1 else w[a] if op == 2 else 1 - w[a])
    return w[out]
assert all(ev(x) == (bin(x).count('1') >= 2) for x in range(R)), 'decoded circuit is wrong'
assert all(g[0] != 3 for g in gates)
json.dump({'m': m, 's': s, 'gates': gates, 'out': out, 'real_gates': len(real)}, open(tag + '.json', 'w'))
print(f'm={m} s={s} SAT {dt:.0f}s real_gates={len(real)} (checked on all {R} inputs)')
