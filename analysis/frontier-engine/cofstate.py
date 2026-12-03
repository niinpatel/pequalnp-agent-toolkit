#!/usr/bin/env python3
"""How many states a frontier certificate needs, at a table's own width and at its cofactors.

The frontier certificate (`runcert.py`, the engine behind the merged `L_meta_*`/`V_meta_*` lower bounds) is a
list of reachable wire sets, so its size is its state count, and the 512 KiB file limit is a state budget. This
script runs that closure on a table and, with `--fix K`, on every cofactor obtained by fixing `K` of the `n`
inputs, which is what gate elimination hands to a lower bound: one eliminated input buys about one gate, at a
table one input narrower.

Usage: cofstate.py n TT cap [cap...] [--fix K] [--timeout S] [--maxst N]
  TT        truth table, a python expression: 14348256266 or 4276676608 * 2**32 + 4269860864
  --fix K   also run the cofactors with K inputs fixed (default 0: the table only)
  --timeout per run, seconds (default 300); a run past it prints `timeout`
  --maxst   state cap per run (default 400000, passed to runcert.py as MAXST); over it prints `capped`

Each row prints states, JSON bytes, the emitted-Lean projection and how it stands against the 524,288 B limit.
The projection is measured, not assumed: 140,506 B of JSON emitted 403,647 B of Lean on the cap-8 certificate of
`analysis/frontier-engine/README.md`, i.e. x2.9.

Exit codes: 0 measured, 2 `runcert.py` is not deployed under $PNP_SCRATCH/tools, 4 a run was capped or timed out.
"""
import os, sys, json, time, shutil, subprocess

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import SCRATCH, RUN

LIMIT = 524288
LEAN_PER_JSON = 2.9


def cofactor(T, n, fixed):
    """The (n - len(fixed))-input table left after fixing `fixed` a dict input -> bool; keeps input order."""
    keeps = [i for i in range(n) if i not in fixed]
    out = 0
    for r in range(1 << n):
        if not (T >> r) & 1:
            continue
        j = 0
        for sh, i in enumerate(keeps):
            if (r >> i) & 1:
                j |= 1 << sh
        out |= 1 << j
    return out


def run(rc, work, n, T, cap, timeout, maxst):
    out = os.path.join(work, 'c_%d_%d.json' % (n, cap))
    t0 = time.time()
    said = ''
    try:
        p = subprocess.run([sys.executable, rc, str(n), str(T), str(cap), '-', out],
                           capture_output=True, text=True, timeout=timeout,
                           env=dict(os.environ, MAXST=str(maxst)))
        said = (p.stdout + p.stderr).strip()
    except subprocess.TimeoutExpired:
        return 'timeout', 0, time.time() - t0
    dt = time.time() - t0
    size = os.path.getsize(out) if os.path.exists(out) else 0
    if os.path.exists(out):
        os.unlink(out)
    if said.startswith('states'):
        return int(said.split()[1]), size, dt
    if 'REACHED goal' in said:                     # a circuit of that size exists: the statement is false
        return 'goal', 0, dt
    if 'TOOBIG' in said:
        return 'capped', 0, dt
    return 'error ' + said[:40], 0, dt


def row(label, states, size, dt):
    lean = int(size * LEAN_PER_JSON) if isinstance(states, int) else 0
    if isinstance(states, int):
        verdict = 'fits' if lean <= LIMIT else 'OVER x%.1f' % (lean / LIMIT)
        shown = f'{lean:,}'
    else:
        verdict = states
        shown = '-'
    print(f'  {label:<22} {str(states) if isinstance(states, int) else "-":>8} {size:>10,} '
          f'{shown:>10} {verdict:<12} {dt:6.1f}s', flush=True)
    return not isinstance(states, int)


def main(argv):
    rc = os.path.join(SCRATCH, 'tools', 'runcert.py')
    if not os.path.isfile(rc):
        print(f'no runcert.py at {rc}; deploy automation/ first (automation/deploy.sh)', file=sys.stderr)
        return 2
    if len(argv) < 3:
        print('usage: cofstate.py n TT cap [cap...] [--fix K] [--timeout S] [--maxst N]', file=sys.stderr)
        return 2
    n = int(argv[0]); T = int(eval(argv[1]))
    rest = argv[2:]
    caps, fix, timeout, maxst = [], 0, 300, 400000
    i = 0
    while i < len(rest):
        if rest[i] == '--fix':
            fix = int(rest[i + 1]); i += 2
        elif rest[i] == '--timeout':
            timeout = int(rest[i + 1]); i += 2
        elif rest[i] == '--maxst':
            maxst = int(rest[i + 1]); i += 2
        else:
            caps.append(int(rest[i])); i += 1
    work = os.path.join(RUN, 'scratch', 'cofstate')
    os.makedirs(work, exist_ok=True)
    capped = False
    print(f'table {T} at n={n}; limit {LIMIT:,} B emitted Lean; {"fixing %d input(s)" % fix if fix else "no cofactor"}')
    print(f'  {"instance":<22} {"states":>8} {"JSON B":>10} {"Lean B":>10} {"verdict":<12} time')
    for cap in caps:
        capped |= row(f'n={n} cap={cap}', *run(rc, work, n, T, cap, timeout, maxst))
    if fix:
        import itertools
        seen = set()
        for idx in itertools.combinations(range(n), fix):
            for vals in itertools.product((False, True), repeat=fix):
                fixed = dict(zip(idx, vals))
                C = cofactor(T, n, fixed)
                m = n - fix
                if C in seen:
                    continue
                seen.add(C)
                tag = 'fix ' + ','.join(('%d=%d' % (k, v)) for k, v in fixed.items())
                for cap in caps:
                    got, size, dt = run(rc, work, m, C, cap, timeout, maxst)
                    capped |= row(f'{tag} n={m} cap={cap}', got, size, dt)
    shutil.rmtree(work, ignore_errors=True)
    return 4 if capped else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
