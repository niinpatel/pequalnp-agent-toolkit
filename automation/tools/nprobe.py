#!/usr/bin/env python3
"""nprobe.py <gap id> [timeout_s]: SAT probe for the two NOT-gate witness families.
  A: 'Six-input monotone f, table ...: a fan-in-two circuit of at most k gates with a one-input NOT gate computes f'
  B: 'Monotone function on 5 inputs, table ...: at most k AND, OR, NOT gates, none dead, a NOT on a gate'
CNF = gentt.py (full basis, padding prefix, every real gate read later, no NOT reads a NOT, output = last gate)
plus: A some gate is NOT; B some NOT reads a gate wire. Decodes, checks with the Lean semantics, writes
scratch/nprobe/<id>.json {n,k,tt,gates,out} on SAT. Prints SAT/UNSAT/TIMEOUT."""
import sys, os, re, json, subprocess, time
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN as P, SCRATCH, CADICAL as CAD
T = SCRATCH + '/tools'; W = SCRATCH + '/nprobe'
gid = sys.argv[1]; to = sys.argv[2] if len(sys.argv) > 2 else '900'
KO = int(sys.argv[3]) if len(sys.argv) > 3 else None; TO = int(sys.argv[4]) if len(sys.argv) > 4 else None  # test overrides
g = {x['id']: x for x in json.load(open(P + '/cache/gaps.json'))['gaps']}[gid]
s_ = g['statement']; k = int(re.search(r'C\.size ≤ (\d+)', s_).group(1))
if 'NestedCover.ReadsBack 5' in s_:
    fam, n = 'B', 5
    bits = [int(b) for b in re.search(r'\(\[([01, ]+)\] : List ℕ\)', s_).group(1).split(', ')]
    assert len(bits) == 32; tt = sum(b << r for r, b in enumerate(bits))
else:
    fam, n = 'A', 6
    a, b = re.search(r'Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)', s_).groups(); tt = int(a) * 2**32 + int(b)
    assert 'g.inputs.length = 1' in s_
if KO is not None: k = KO
if TO is not None: tt = TO
tag = gid if KO is None and TO is None else f'test/{gid}-k{k}'
R = 1 << n; A_ = R + n + k + 2
ix = lambda kd, j, a: (kd * (k + 1) + j) * A_ + a
cnf = f'{W}/{tag}.cnf'
subprocess.run([sys.executable, T + '/gentt.py', str(n), str(k), str(tt), cnf], check=True, stderr=subprocess.DEVNULL)
lines = open(cnf).read().split('\n'); hdr = lines[0].split(); body = [l for l in lines[1:] if l]
extra = [[-(ix(7, j, 0) + 1), -(ix(0, j, 3) + 1)] for j in range(k)]  # a padding gate is not the NOT
# at most one source per operand and one output wire (gentt.py has only at-least-one; without these a model may
# name two equal wires and the decoded circuit can have a dead gate)
for j in range(k):
    for sd in (1, 2):
        for u in range(n + j + 1):
            for v in range(u): extra.append([-(ix(sd, j, u) + 1), -(ix(sd, j, v) + 1)])
for u in range(n + k + 1):
    for v in range(u): extra.append([-(ix(6, 0, u) + 1), -(ix(6, 0, v) + 1)])
if fam == 'A': extra.append([ix(0, j, 3) + 1 for j in range(k)])
else:
    z = lambda j: ix(10, j, 0) + 1
    for j in range(k):
        extra.append([-z(j), ix(0, j, 3) + 1])
        extra.append([-z(j)] + [ix(1, j, w) + 1 for w in range(n, n + j)])
    extra.append([z(j) for j in range(k)])
nv = 11 * (k + 1) * A_
with open(cnf, 'w') as o:
    o.write(f'p cnf {nv} {len(body) + len(extra)}\n'); o.write('\n'.join(body) + '\n')
    for c in extra: o.write(' '.join(map(str, c)) + ' 0\n')
t0 = time.time()
r = subprocess.run(['timeout', to, CAD, '-q', cnf], capture_output=True, text=True); os.unlink(cnf)
if r.returncode == 10: open(f'{W}/{tag}.sol', 'w').write(r.stdout)  # kept in case decoding fails
dt = time.time() - t0
if r.returncode == 20: print(gid, fam, 'k', k, 'UNSAT', '%.0fs' % dt); sys.exit(0)
if r.returncode != 10: print(gid, fam, 'k', k, 'TIMEOUT/rc', r.returncode, '%.0fs' % dt); sys.exit(0)
val = set(int(x) for l in r.stdout.split('\n') if l.startswith('v ') for x in l[2:].split() if int(x) > 0)
raw = []
for j in range(k):
    op = [t for t in range(4) if ix(0, j, t) + 1 in val][0]
    a = [w for w in range(n + j + 1) if ix(1, j, w) + 1 in val][0]
    b = [w for w in range(n + j + 1) if ix(2, j, w) + 1 in val][0]
    raw.append((op, a, b))
so = [w for w in range(n + k + 1) if ix(6, 0, w) + 1 in val][0]
remap = {i: i for i in range(n)}; gates = []
for j, (op, a, b) in enumerate(raw):
    if op == 2: assert a == b == n + j; continue
    remap[n + j] = n + len(gates)
    gates.append(('not', [remap[a]]) if op == 3 else (('and' if op == 0 else 'or'), [remap[a], remap[b]]))
out = remap[so]
# Lean semantics check
def ev(x):
    w = list(x)
    for op, ins in gates:
        v = [w[i] if i < len(w) else False for i in ins]
        w.append(all(v) if op == 'and' else any(v) if op == 'or' else not (v[0] if v else False))
    return w[out] if out < len(w) else False
for r_ in range(R):
    x = [bool((r_ >> i) & 1) for i in range(n)]
    assert ev(x) == bool((tt >> r_) & 1), 'wrong value'
m = len(gates); assert m <= k
assert all(op != 'not' or len(ins) == 1 for op, ins in gates)
assert any(op == 'not' for op, ins in gates)
if fam == 'B':
    assert all(i < n + j for j, (op, ins) in enumerate(gates) for i in ins)
    assert all(out == n + j or any(n + j in gates[i][1] for i in range(j + 1, m)) for j in range(m))
    assert all(not (op == 'not' and ins[0] >= n and gates[ins[0] - n][0] == 'not') for op, ins in gates)
    assert any(op == 'not' and ins[0] >= n for op, ins in gates)
json.dump(dict(gid=gid, fam=fam, n=n, k=k, tt=tt, gates=gates, out=out), open(f'{W}/{tag}.json', 'w'))
print(gid, fam, 'k', k, 'SAT', m, 'gates', '%.0fs' % dt, gates, 'out', out)
