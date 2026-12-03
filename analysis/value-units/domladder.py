#!/usr/bin/env python3
"""The sliced-domain ("bar" + cut-hint) engine, measured off the merged corpus.

Every merged `L_meta_*` file that carries this engine proves `Lower dom roots goal L` for one cofactor `dom`
(a mask of cells of the table) and assembles the bound the statement needs from those, by three moves:
a *direct* search certificate in `namespace S_<d>` (`low_<d> := S_<d>.noCircuit`), a `lower_slice` rung that
pays +1 per essential single, and a free `lower_iso` transfer. This script reads those artefacts back, so a
worker can see the band the engine actually reaches instead of guessing it.

Usage:
  domladder.py                  the surface: one row per (top-domain cells, bound), plus every cofactor domain
  domladder.py --file NAME      one file: its ladder, bounds, state counts (`NAME` is a prefix, e.g. L_meta_12112)
  domladder.py --cells 64       only rows for one cell count

Output is measured, not modelled: `states` is the sum of the `NN` table of the certificate (the search's size),
`namespace B` the bytes that certificate occupies, `file B` the whole merged file against the 524,288 B limit.

Exit codes: 0 measured, 2 no clone with an Outside/ tree, 3 the named file does not carry the engine.
"""
import os, re, sys, glob, statistics, collections

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import CLONE

LIMIT = 524288                       # the checker's file limit, in bytes
ENGINE = 'def bar '                  # the pruning core of this engine; absent from the NatRun frontier
DOM = re.compile(r'^def dom_(\d+) : Nat := 0x([0-9a-f]+)', re.M)
LOW = re.compile(r'^theorem low_(\d+) : Lower dom_(\d+) roots_\d+ goal_\d+ (\d+)', re.M)
DIRECT = re.compile(r'^theorem low_(\d+) :[^\n]*noCircuit', re.M)
NS = re.compile(r'^namespace S_(\d+)\n(.*?)^end S_\1', re.M | re.S)
NN = re.compile(r'def NN : Nat → Nat\n((?:\s*\|[^\n]*\n)+)')
PAIRS = re.compile(r'def pairsG : List \(Nat × Nat\) := (\[[^\]]*\])')


def survey_one(path):
    """One merged file: every cofactor domain with its bound, certificate state count and certificate bytes."""
    with open(path, 'r', errors='ignore') as f:
        s = f.read()
    if ENGINE not in s:
        return None
    doms = {int(m.group(1)): int(m.group(2), 16) for m in DOM.finditer(s)}
    lows = {int(m.group(1)): (int(m.group(3)), int(m.group(2))) for m in LOW.finditer(s)}
    if not doms or not lows:
        return None
    direct = {int(m.group(1)) for m in DIRECT.finditer(s)}
    ns = {}
    for m in NS.finditer(s):
        d, body = int(m.group(1)), m.group(2)
        nn = NN.search(body)
        states = sum(int(x.group(2)) for x in re.finditer(r'\|\s*(\d+)\s*=>\s*(\d+)', nn.group(1))) if nn else 0
        pr = PAIRS.search(body)
        ns[d] = (states, len(body), len(re.findall(r'\(\d+,\s*\d+\)', pr.group(1))) if pr else 0)
    cofs = []
    for d, (L, mask) in lows.items():
        if d not in doms:
            continue
        states, bytes_, pairs = ns.get(d, (-1, 0, 0))
        cofs.append(dict(dom=d, cells=doms[d].bit_count(), L=L, direct=d in direct,
                         states=states, bytes=bytes_, pairs=pairs))
    top = max(cofs, key=lambda c: (c['cells'], c['L']))
    return dict(path=path, bytes=os.path.getsize(path), cofactors=cofs, top=top)


def med(xs):
    xs = list(xs)
    return int(statistics.median(xs)) if xs else 0


def show_file(r):
    print(f'{os.path.basename(r["path"])}: {len(r["cofactors"])} cofactors, {r["bytes"]:,} B '
          f'({100 * r["bytes"] / LIMIT:.0f}% of the limit)')
    print(f'  {"cells":>6} {"L":>3} {"direct":>7} {"states":>7} {"pairs":>6} {"cert B":>9}')
    for c in sorted(r['cofactors'], key=lambda c: (-c['cells'], -c['L'])):
        print(f'  {c["cells"]:>6} {c["L"]:>3} {str(c["direct"]):>7} {c["states"]:>7} {c["pairs"]:>6} {c["bytes"]:>9,}')
    t = r['top']
    print(f'  top domain: {t["cells"]} cells, bound {t["L"]}, direct={t["direct"]}, {t["states"]} states, '
          f'{t["bytes"]:,} B = {100 * t["bytes"] / r["bytes"]:.0f}% of the file')


def main(argv):
    out = os.path.join(CLONE, 'lean', 'PEqualNP', 'Outside')
    if not os.path.isdir(out):
        print(f'no Outside/ tree at {out}; set $PNP_CLONE', file=sys.stderr)
        return 2
    rows = [r for r in (survey_one(p) for p in glob.glob(os.path.join(out, '*.lean'))) if r]
    if '--file' in argv:
        want = argv[argv.index('--file') + 1]
        hit = [r for r in rows if os.path.basename(r['path']).startswith(want)]
        if not hit:
            print(f'{want} does not carry the sliced-domain engine', file=sys.stderr)
            return 3
        show_file(hit[0])
        return 0
    only = int(argv[argv.index('--cells') + 1]) if '--cells' in argv else None

    print(f'{len(rows):,} merged files carry the engine; {sum(len(r["cofactors"]) for r in rows):,} cofactor '
          f'domains; file limit {LIMIT:,} B')
    print()
    print('== by top domain (the domain the statement is proved on)')
    print(f'  {"cells":>6} {"files":>6} {"med L":>6} {"max L":>6} {"med states":>11} {"med cert B":>11} '
          f'{"med file B":>11} {"max file B":>11}')
    g = collections.defaultdict(list)
    for r in rows:
        if r['top'] and (only is None or r['top']['cells'] == only):
            g[r['top']['cells']].append(r)
    for c in sorted(g):
        a = g[c]
        print(f'  {c:>6} {len(a):>6} {med(x["top"]["L"] for x in a):>6} {max(x["top"]["L"] for x in a):>6} '
              f'{med(x["top"]["states"] for x in a):>11} {med(x["top"]["bytes"] for x in a):>11,} '
              f'{med(x["bytes"] for x in a):>11,} {max(x["bytes"] for x in a):>11,}')
    print()
    print('== every cofactor domain, by cell count and bound')
    print(f'  {"cells":>6} {"L":>3} {"domains":>8} {"min states":>10} {"med states":>10} {"max states":>10} '
          f'{"min cert B":>10} {"med cert B":>10} {"max cert B":>10}')
    cell = collections.defaultdict(list)
    for r in rows:
        for c in r['cofactors']:
            if c['states'] >= 0:
                cell[(c['cells'], c['L'])].append(c)
    for (cells, L) in sorted(cell):
        if only is not None and cells != only:
            continue
        a = cell[(cells, L)]
        print(f'  {cells:>6} {L:>3} {len(a):>8} {min(c["states"] for c in a):>10} '
              f'{med(c["states"] for c in a):>10} {max(c["states"] for c in a):>10} '
              f'{min(c["bytes"] for c in a):>10,} {med(c["bytes"] for c in a):>10,} '
              f'{max(c["bytes"] for c in a):>10,}')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
