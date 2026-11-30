#!/usr/bin/env python3
"""notgate_sat.py <gap id> [--maxs S] [--mode mono|onenot] [--timeout SECS] -- settle a one-NOT unit by SAT.

The units of this family say "at fan-in two, one NOT gate saves nothing on <edges>", i.e. for every gate
list with at most one NOT gate computing edge detection there is a monotone gate list of no greater size.
The deciding number is the monotone optimum m: a *saving* exists iff some one-NOT circuit is smaller, and
that is a refutation of the unit (the desk accepts a counterexample as an answer).

This searches the enc2 CNF (the mirror of PEqualNP.Library.LRAT.LinkN2's formula) at each size, with the
op set restricted on top of it:
  --mode mono     no NOT gates at all            -> the monotone optimum
  --mode onenot   at most one NOT gate           -> the one-NOT optimum
A SAT model decodes to a gate list; an UNSAT size is a bound at that size. Exit: 0 SAT (prints the size
and the gate list), 1 nothing up to --maxs, 2 bad input.
"""
import json, os, re, subprocess, sys, time

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN, CLONE       # repo-wide constants; see automation/tools/pnp_config.py
HERE = os.path.dirname(os.path.abspath(__file__))
CAD = os.environ.get('PNP_CADICAL') or 'cadical'

def opt(name, dflt=None):
    a = sys.argv
    if name in a:
        i = a.index(name); v = a[i + 1]; del a[i:i + 2]; return v
    return dflt

def edge_table(edges, n):
    """truth table over n inputs: f(x) = some listed edge has both ends set"""
    tt = 0
    for x in range(1 << n):
        if any((x >> u) & 1 and (x >> v) & 1 for u, v in edges):
            tt |= 1 << x
    return tt

def add_restrictions(cnf_text, n, s, mode):
    """append the op-set clauses: no NOT, or at most one NOT (pairwise)"""
    R = 1 << n; A = R + n + s + 2
    def ix(kd, j, a): return (kd * (s + 1) + j) * A + a + 1
    out = []
    if mode == 'mono':
        for j in range(s): out.append([-ix(0, j, 3)])
    else:
        for i in range(s):
            for j in range(i + 1, s): out.append([-ix(0, i, 3), -ix(0, j, 3)])
    lines = cnf_text.split('\n')
    head = lines[0].split()
    nv, nc = int(head[2]), int(head[3])
    body = [l for l in lines[1:] if l.strip()]
    body += [' '.join(map(str, c)) + ' 0' for c in out]
    return f'p cnf {nv} {len(body)}\n' + '\n'.join(body) + '\n'

def decode(model, n, s):
    R = 1 << n; A = R + n + s + 2
    val = set()
    for line in open(model):
        if line.startswith('v'):
            val |= {int(t) for t in line.split()[1:] if t != '0'}
    T = lambda kd, j, a: ((kd * (s + 1) + j) * A + a + 1) in val
    gates = []
    for j in range(s):
        ops = [a for a in range(4) if T(0, j, a)]
        if not ops: return None
        a = ops[0]
        s1 = [k for k in range(n + j + 1) if T(1, j, k)]
        s2 = [k for k in range(n + j + 1) if T(2, j, k)]
        if a == 0: gates.append(('and', [s1[0], s2[0]] if s1 and s2 else []))
        elif a == 1: gates.append(('or', [s1[0], s2[0]] if s1 and s2 else []))
        elif a == 2: gates.append(('and', []))
        else: gates.append(('not', [s1[0]]))
    so = [k for k in range(n + s + 1) if T(6, 0, k)]
    return (gates, so[0] if so else None)

def main():
    gid = sys.argv[1]
    maxs = int(opt('--maxs', '18')); mode = opt('--mode', 'onenot'); tmo = int(opt('--timeout', '300'))
    g = json.load(open(os.path.join(CLONE, '.pnp', gid + '.json'))); g = g.get('gap', g)
    stmt = g.get('statement') or ''
    m = re.search(r'\[([0-9, ]{20,})\]\s*:\s*List', stmt)
    if not m: print('no edge list in the statement'); return 2
    ep = [int(x) for x in m.group(1).split(',') if x.strip()]
    edges = [(min(ep[2*i], ep[2*i+1]), max(ep[2*i], ep[2*i+1])) for i in range(len(ep)//2)]
    n = 1 + max(max(e) for e in edges)
    tt = edge_table(edges, n)
    work = os.path.join(RUN, 'scratch', gid); os.makedirs(work, exist_ok=True)
    os.environ['TMPDIR'] = work
    gen = os.path.join(work, 'gennot_tt.py')
    if not os.path.exists(gen):
        subprocess.run(['cp', os.path.join(HERE, '..', 'value-units', 'gennot_tt.py'), gen], check=True)
    print(f'{gid}: {n} vertices, {len(edges)} edges, mode {mode}', flush=True)
    for s in range(1, maxs + 1):
        cnf = os.path.join(work, f'cnf_{mode}_s{s}.cnf')
        r = subprocess.run([sys.executable, gen, str(n), str(s), str(tt), cnf], capture_output=True, text=True)
        if r.returncode != 0: print('generator failed:', r.stderr[-300:]); return 2
        txt = add_restrictions(open(cnf).read(), n, s, mode)
        open(cnf, 'w').write(txt)
        model = os.path.join(work, f'model_{mode}_s{s}.txt')
        t0 = time.time()
        with open(model, 'w') as fh:
            r = subprocess.run(['timeout', str(tmo), CAD, '-q', cnf], stdout=fh, stderr=subprocess.DEVNULL)
        dt = time.time() - t0
        if r.returncode == 10:
            dec = decode(model, n, s)
            print(f'SAT at s={s} ({dt:.0f}s): {dec[0]}, output {dec[1]}', flush=True)
            return 0
        if r.returncode == 20:
            print(f'  s={s}: UNSAT ({dt:.0f}s)', flush=True)
            os.unlink(cnf)
            continue
        print(f'  s={s}: no answer in {dt:.0f}s (timeout)', flush=True)
    print('nothing up to', maxs)
    return 1

if __name__ == '__main__':
    sys.exit(main())
