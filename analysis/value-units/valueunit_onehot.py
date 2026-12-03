#!/usr/bin/env python3
"""Run the exact-size ladder for one posted one-hot `Fin 6 x Fin 6` value unit.

Reads the unit's template from the shared feed (automation/tools/deskjson.py: one download at a time, a
conditional GET, cached 10 min), takes the table out of the `Represents` line, and asks cadical for
`s = lo, lo+1, ...` in the class the template quantifies over:

  Monotone2                     AND/OR only
  FanInTwo, no notCount         AND/OR/NOT, any number of NOT gates
  FanInTwo + notCount <= 1      AND/OR/NOT with the NOT budget as a further constraint

The ladder stops at the first SAT (the exact minimum is that size) and prints UNSAT verdicts up to it.
No desk traffic, no clone writes: this is the feed and the solver only.

Usage: valueunit_onehot.py <gap id> [--lo N] [--hi N] [--timeout S] [--keep]
  --lo, --hi    the sizes to try, inclusive; default is `value_max - 4 .. value_max`
  --timeout S   per-instance cadical budget, default 900
  --keep        keep the CNFs under $PNP_RUN/scratch/onehot/

Exit codes: 0 a verdict was found (prints the exact size when a SAT closes it), 1 no verdict in budget,
2 bad input or the unit is not one-hot, 3 cadical not found.
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE] + [os.path.join(HERE, d) for d in
                          ('../../automation/tools', '../../../automation/tools', '.')]


def feed_unit(gid):
    import deskjson
    for g in deskjson.load().get('gaps') or []:
        if g.get('id') == gid:
            return g
    return None


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    if len(args) != 1:
        print(__doc__.strip().split('Usage:')[1].split('\n')[0], file=sys.stderr)
        return 2
    gid = args[0]
    opts = dict(a[2:].split('=', 1) for a in sys.argv[1:] if a.startswith('--') and '=' in a)
    keep = '--keep' in sys.argv
    g = feed_unit(gid)
    if g is None:
        print(f'{gid}: not in the feed', file=sys.stderr)
        return 2
    tpl = g.get('template') or g.get('statement') or ''
    m = re.search(r'Nat\.testBit\s+(\d+)\s+\(6 \*', tpl)
    if not m:
        print(f'{gid}: not a one-hot Fin 6 x Fin 6 unit', file=sys.stderr)
        return 2
    T = int(m.group(1))
    vmax = g.get('value_max') or 0
    lo = int(opts.get('lo', max(0, vmax - 4)))
    hi = int(opts.get('hi', vmax))
    tmo = int(opts.get('timeout', 900))
    if 'Monotone2 C' in tpl:
        cls, flag = 'monotone', None
    elif 'FanInTwo C' in tpl:
        cls = 'fanintwo'
        flag = '--fanintwo'
        nc = re.search(r'notCount C ≤ (\d+)', tpl)
        if nc and int(nc.group(1)) != 1:
            print(f'{gid}: notCount <= {nc.group(1)} is not a ladder this script encodes', file=sys.stderr)
            return 2
    else:
        print(f'{gid}: class not recognised', file=sys.stderr)
        return 2

    from pnp_config import SCRATCH, CADICAL
    outdir = os.path.join(SCRATCH, 'onehot')
    os.makedirs(outdir, exist_ok=True)
    print(f'{gid} table={T} value_max={vmax} class={cls} ladder {lo}..{hi} timeout {tmo}s')
    verdicts = {}
    for s in range(lo, hi + 1):
        cnf = os.path.join(outdir, f'{gid}_{cls}_{s}.cnf')
        cmd = [sys.executable, os.path.join(HERE, 'gen_onehot.py'), str(T), str(s), cnf]
        if flag:
            cmd.append(flag)
        subprocess.run(cmd, check=True, stderr=subprocess.DEVNULL)
        try:
            r = subprocess.run([CADICAL, '--quiet', cnf], capture_output=True, text=True, timeout=tmo)
            first = (r.stdout or '').strip().split('\n')[0]
        except subprocess.TimeoutExpired:
            first = f'no verdict in {tmo}s'
        verdicts[s] = first
        print(f'  s={s}: {first}')
        if not keep:
            os.path.exists(cnf) and os.remove(cnf)
        if 'SATISFIABLE' in first and 'UNSAT' not in first:
            print(f'{gid}: exact size {s} in this class (SAT at {s}, UNSAT at every smaller size tried)')
            return 0
    unresolved = [s for s, v in verdicts.items() if 'UNSAT' not in v]
    if unresolved:
        print(f'{gid}: no exact size; unresolved at {unresolved}', file=sys.stderr)
        return 1
    print(f'{gid}: no circuit at any size <= {hi}; the unit needs a value above {hi}', file=sys.stderr)
    return 1


if __name__ == '__main__':
    sys.exit(main())
