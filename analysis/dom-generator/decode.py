#!/usr/bin/env python3
"""Read a merged sliced-domain certificate back out of its packed base-16 data.

This is the oracle-reading half of the generator `analysis/value-units/README.md` says is missing. A merged file
like `L_meta_10652.lean` proves `Lower dom roots goal L` by listing reachable wire sets and packing them into
`Nat` literals; this script unpacks one namespace's states, re-checks the predicate the Lean file discharges with
`decide +kernel`, and prints the shape of the search (states per level, cut pairs, the root bank).

Packing, as the framework defines it (`fld w T i` truncates to a `w`-bit field):

  wireAt i        = fld (dictB (i/128) (i/8 % 16)) 256 (i % 8)        -- 8 wires per dict word
  S s j           = stateWires (packed &&& 15) (packed >>> 4)
                    packed = fld (stateB s (j/256) (j/16 % 16)) (stateW s) (j % 16)   -- 16 slots per word
  stateWires 0 _  = []; stateWires (n+1) ids = wireAt (ids &&& 7) :: stateWires n (ids >>> 3)

Checks (`--check`, the default): every state's wires are distinct on the domain, every listed pair is a real cut
(`dom` has both points, the goal does not), and every proper sublist of the root bank is already covered by a
pair — which is `proper_failG` in the Lean file, there discharged by `decide +kernel`.

Usage:
  decode.py FILE NAMESPACE [--check]      e.g. decode.py L_meta_10652.lean S_79
  decode.py FILE --namespaces             list the namespaces and their bounds
  decode.py FILE NAMESPACE --states       print every decoded state

Exit codes: 0 decoded and every requested check passed, 1 a check failed, 2 the file or namespace was not found.
"""
import os, re, sys

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import CLONE


def parse_hex_table(src, name, arity):
    """`def <name> : Nat → ... → Nat | a, b => 0x..` -> dict of tuple -> int (the `_ => 0` arm dropped)."""
    out = {}
    block = re.search(r'^def %s : [^\n]*\n((?:\s*\|[^\n]*\n)+)' % re.escape(name), src, re.M)
    if not block:
        return out
    for line in block.group(1).split('\n'):
        m = re.match(r'\s*\|(.*?)=>\s*0x([0-9a-fA-F]+)\s*$', line)
        if not m:
            continue
        keys = tuple(int(x) for x in m.group(1).split(','))
        if len(keys) == arity:
            out[keys] = int(m.group(2), 16)
    return out


def parse_nat_table(src, name, arity):
    """`def <name> : Nat → Nat | 5 => 19` -> dict of tuple -> int (decimal arms, unlike the packed tables)."""
    out = {}
    block = re.search(r'^def %s : [^\n]*\n((?:\s*\|[^\n]*\n)+)' % re.escape(name), src, re.M)
    for line in (block.group(1).split('\n') if block else []):
        m = re.match(r'\s*\|([\d,\s]+)=>\s*(\d+)\s*$', line)
        if m:
            keys = tuple(int(x) for x in m.group(1).split(','))
            if len(keys) == arity:
                out[keys] = int(m.group(2))
    return out


def parse_def(src, name):
    m = re.search(r'^def %s : Nat := 0x([0-9a-fA-F]+)' % re.escape(name), src, re.M)
    return int(m.group(1), 16) if m else None


def parse_list(src, name):
    m = re.search(r'^def %s : List Nat :=\s*\[([^\]]*)\]' % re.escape(name), src, re.M)
    if not m:
        return None
    return [int(x, 0) for x in (t.strip() for t in m.group(1).split(',')) if x]


def parse_roots(src, name):
    """`roots_<d>` is a list of `xs256.getD <k> 0` indices into the input-wire list, or of literals."""
    m = re.search(r'^def %s : List Nat :=\s*\[([^\]]*)\]' % re.escape(name), src, re.M)
    if not m:
        return None
    out, xs = [], parse_list(src, 'xs256') or []
    for item in m.group(1).split(','):
        item = item.strip()
        if not item:
            continue
        g = re.match(r'\w+\.getD\s+(\d+)\s+0$', item)
        out.append(xs[int(g.group(1))] if g else int(item, 0))
    return out


def parse_pairs(src, name):
    m = re.search(r'^def %s : List \(Nat × Nat\) :=\s*\[([^\]]*)\]' % re.escape(name), src, re.M)
    if not m:
        return None
    return [(int(a), int(b)) for a, b in re.findall(r'\((\d+),\s*(\d+)\)', m.group(1))]


def parse_nn(src):
    out = {}
    block = re.search(r'^def NN : Nat → Nat\n((?:\s*\|[^\n]*\n)+)', src, re.M)
    for m in re.finditer(r'\|\s*(\d+)\s*=>\s*(\d+)', block.group(1) if block else ''):
        out[int(m.group(1))] = int(m.group(2))
    return out


def field(w, word, i):
    """fld word w i: the i-th w-bit field of a Nat literal (the framework keeps 8 or 16 per word)."""
    return (word >> (w * i)) & ((1 << w) - 1)


class Cert:
    def __init__(self, src, ns):
        self.ns = ns
        self.dom = parse_def(src, 'dom_' + ns)
        self.goal = parse_def(src, 'goal_' + ns)
        self.roots = parse_roots(src, 'roots_' + ns)
        body = self.body(src, ns)
        if body is None:
            raise KeyError(ns)
        self.nn = parse_nn(body)
        self.pairs = parse_pairs(body, 'pairsG') or []
        self.pool = parse_list(body, 'pool6G') or []
        self.stateB = parse_hex_table(body, 'stateB', 3)
        self.stateW = {k[0]: v for k, v in parse_nat_table(body, 'stateW', 1).items()}
        # the id width and the wire cap are per namespace: `stateWires` picks its own field width for the ids,
        # and `wireSAt i = if i < cap then wireAt i else 0` is what the hash-table lookups see
        m = re.search(r'wireAt \(fld ids (\d+) 0\)', body)
        self.idW = int(m.group(1)) if m else 3
        m = re.search(r'wireSAt \(i : Nat\) : Nat := if i < (\d+) then wireAt i else 0', body)
        self.cap = int(m.group(1)) if m else None
        self.dictB = parse_hex_table(body, 'dictB', 2)

    @staticmethod
    def body(src, ns):
        m = re.search(r'^namespace S_%s\n(.*?)^end S_%s' % (re.escape(ns), re.escape(ns)), src, re.M | re.S)
        return m.group(1) if m else None

    def wire(self, i):
        return field(256, self.dictB.get((i // 128, i // 8 % 16), 0), i % 8)

    def state(self, s, j, clamped=False):
        w = self.stateW.get(s, 0)
        packed = field(w, self.stateB.get((s, j // 256, j // 16 % 16), 0), j % 16)
        n, ids, wires, mask = packed & 15, packed >> 4, [], (1 << self.idW) - 1
        for _ in range(n):
            i = ids & mask
            wires.append(0 if (clamped and self.cap is not None and i >= self.cap) else self.wire(i))
            ids >>= self.idW
        return wires

    def states(self):
        for s in sorted(self.nn):
            yield s, [self.state(s, j) for j in range(self.nn[s])]

    def covered(self, ws):
        """unorientedCov pairs ws: every cut pair has a wire in ws that tells its two points apart."""
        return all(any(((w >> u) & 1) != ((w >> v) & 1) for w in ws) for u, v in self.pairs)


def check(c):
    ok = True
    d, T = c.dom, c.goal
    if d is None or T is None:
        print('  no dom_/goal_ in this namespace', file=sys.stderr)
        return False
    bad_pairs = [(u, v) for u, v in c.pairs
                 if not ((d >> u) & 1) or not ((d >> v) & 1) or ((T >> u) & 1) or not ((T >> v) & 1)]
    if bad_pairs:
        ok = False
        print(f'  FAIL {len(bad_pairs)} pair(s) are not a cut inside the domain, e.g. {bad_pairs[:3]}')
    else:
        print(f'  pairs: {len(c.pairs)} cuts, all with both points in dom and T=false/T=true')
    roots = [r & d for r in c.roots] if c.roots else []
    if roots:
        if len(set(roots)) != len(roots):
            ok = False
            print('  FAIL the root bank has repeated wires on the domain')
        sublists = [roots[i] for i in range(len(roots))]
        proper = [[]]
        for w in sublists:
            proper += [p + [w] for p in proper]
        proper = [p for p in proper if p != roots]
        bad = [p for p in proper if c.covered(p)]
        if bad:
            ok = False
            print(f'  FAIL {len(bad)} proper sublist(s) of the root bank still separate every cut, e.g. '
                  f'{[[hex(w) for w in p] for p in bad[:1]]}')
        else:
            print(f'  root bank: {len(roots)} wires; all {len(proper)} proper sublists fail the cut test '
                  f'(proper_failG), and the bank itself passes it')
        if not c.covered(roots):
            ok = False
            print('  FAIL the root bank does not separate the cuts: it is not a reachable bank (unorientedCov_ok)')
    print(f'  layout: {c.idW}-bit wire ids' + (f', cap {c.cap}' if c.cap is not None else ''))
    for s, states in c.states():
        for j, ws in enumerate(states):
            if len(set(ws)) != len(ws):
                ok = False
                print(f'  FAIL state s={s} i={j} repeats a wire on the domain')
            if any(((w & d) != w) for w in ws):
                ok = False
                print(f'  FAIL state s={s} i={j} has a wire outside the domain')
    print(f'  states: ' + ', '.join(f's={s}:{len(v)}' for s, v in c.states()))
    return ok


def main(argv):
    if not argv:
        print(__doc__.strip().split('\n\n')[-2], file=sys.stderr)
        return 2
    path = argv[0]
    if not os.path.isabs(path) and not os.path.exists(path):
        path = os.path.join(CLONE, 'lean', 'PEqualNP', 'Outside', path)
    if not os.path.exists(path):
        print(f'no such file: {argv[0]}', file=sys.stderr)
        return 2
    src = open(path, 'r', errors='ignore').read()
    names = re.findall(r'^theorem low_(\d+) : Lower dom_\d+ roots_\d+ goal_\d+ (\d+)', src, re.M)
    if '--namespaces' in argv or len(argv) < 2:
        print(f'{os.path.basename(path)}: {len(names)} cofactor namespaces')
        for d, L in names:
            print(f'  S_{d}: bound {L}')
        return 0
    ns = argv[1][2:] if argv[1].startswith('S_') else argv[1]
    try:
        c = Cert(src, ns)
    except KeyError:
        print(f'no S_{ns} namespace: dom_{ns} is derived (lower_iso/lower_slice), not certified directly',
              file=sys.stderr)
        return 2
    print(f'{os.path.basename(path)} S_{ns}: dom {bin(c.dom or 0).count("1")} cells, '
          f'{len(c.roots or [])} roots, {len(c.pairs)} pairs, {len(c.nn)} levels')
    ok = check(c)
    if '--states' in argv:
        for s, states in c.states():
            for j, ws in enumerate(states):
                print(f'  S {s} {j} = ' + ', '.join(hex(w) for w in ws))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
