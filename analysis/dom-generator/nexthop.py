#!/usr/bin/env python3
"""The successor enumeration of the sliced-domain search, checked against a merged namespace.

`bar` refutes a bank by checking that every predecessor — the bank one gate earlier — is already in the table.
This script implements that one step (`next`: take a wire out of a bank, put its operand(s) back) with the
framework's own rules, then runs the check on a real listed state: every predecessor must be in the previous
level's table, or the search must have pruned it (`scr`'s potential, `cutHitH`'s cut hint).

Rules, from the framework (`RunD`, `Avail`, `next`):

  negD d a   = (a ^^^ universe) &&& d            -- the NOT of a, on the domain
  andD d a b = (a &&& b) &&& d ; orD likewise
  Avail d bank w = w&&&d is 0 or d, or equals some bank wire on d
  a gate result may also drop its operands (`kept`), which is what compresses a bank

A bank at level s holds at most s + 1 wires, the roots sit at level |roots| - 1, and top-down is the direction
`bar` checks; so for a state at level s the predecessors are the level-(s-1) banks it could have come from.

Usage: nexthop.py FILE NAMESPACE [LEVEL [INDEX]]
  with no level: check the deepest listed state (the one whose predecessors must all be in the table)
Exit codes: 0 every predecessor accounted for, 1 some predecessor is neither listed nor prunable,
            2 the file or namespace was not found.
"""
import os, sys, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('decode', os.path.join(HERE, 'decode.py'))
decode = importlib.util.module_from_spec(spec)
spec.loader.exec_module(decode)


def value6(a, b, c, d, e, f):
    """The framework's subadditive potential on six booleans (`value6`): subadditive under AND and OR."""
    x = int(b) + int(c)
    y = int(not e) + int(not f)
    if a:
        return y if d else max(x, max(y, x + y - 1))
    return 0 if d else x


def eval6(cells, v):
    """`eval6 a b c d e f v`: the potential read off the six cells of the wire."""
    return value6(*[(v >> k) & 1 for k in cells])


def score_check(d, y, s, bank, code):
    """`scoreCheck`: this six-cell code proves the bank's total score is below the goal's, so it cannot compute it."""
    cells = [(code >> (8 * i)) & 255 for i in range(6)]
    if not all((d >> k) & 1 for k in cells):
        return False
    if len(bank) != s + 1:
        return False
    return sum(eval6(cells, w) for w in bank) < eval6(cells, y)


def scr(d, y, s, pool, bank):
    """`scr`: some code in the pool kills this bank."""
    if len(bank) != s + 1:
        return False
    return any(score_check(d, y, s, bank, code) for code in pool)


def universe(d):
    return d


def neg(d, a):
    return (a ^ universe(d)) & d


def conj(d, a, b):
    return (a & b) & d


def disj(d, a, b):
    return (a | b) & d


def const(d, w):
    v = w & d
    return v == 0 or v == d


def avail(d, bank, w):
    v = w & d
    return v == 0 or v == d or any((x & d) == v for x in bank)


def predecessors(d, bank):
    """Every level-(s-1) bank this bank could have come from: pick a wire, put back what computed it.

    Transcribed from `nextD_cov`/`nextD_decor`, which matters in two places that a looser reading gets wrong:

      * the base list is `ra.erase db` with `ra = dws.erase da`, so an operand is *removed* from the base and
        added back only by the `kept` variants. Carrying `rest` as the base instead duplicates `a` and `b`,
        which inflates a bank's length - and length is what `coversP` and `run_len` test against `s + 1`, so a
        duplicated bank is neither the bank the framework would have built nor a legal one.
      * the new wire must not already be a wire of the successor (`!(dws.any fun x => x.1 == w)`).

    Yields (the level-(s-1) bank this came from, the predecessor bank).
    """
    seen = set()
    bank = list(dict.fromkeys(w & d for w in bank))

    def out(nb):
        key = frozenset(nb)
        if key in seen:
            return None
        seen.add(key)
        return [w & d for w in nb]

    for i, u in enumerate(bank):
        ra = bank[:i] + bank[i + 1:]
        # NOT: u = neg v, put v back (and optionally keep u as well)
        v = neg(d, u)
        if not const(d, v) and v not in bank:
            for nb in ([v] + ra, [v, u] + ra):
                got = out(nb)
                if got is not None:
                    yield ra, got
        # AND/OR: u = a op b with a, b in the smaller bank, a <= b
        for ai, a in enumerate(ra):
            rb = ra[:ai] + ra[ai + 1:]
            for b in rb:
                if a > b:
                    continue
                bi = rb.index(b)
                r = rb[:bi] + rb[bi + 1:]
                for op in (conj, disj):
                    w = op(d, a, b)
                    if w == 0 or w == d or w in bank:
                        continue
                    for nb in ([w] + r, [w, a] + r, [w, b] + r, [w, a, b] + r):
                        got = out(nb)
                        if got is not None:
                            yield ra, got


def check(c, s, j, pool=None, hints=None):
    """Every predecessor of a listed state must be either listed itself, or refuted by the framework's own rules.

    With `hints` (a `cuthint.Hints`), all three admissible reasons are checked, on the canonical form `bar`
    uses; without it only the potential, which is what `nexthop.py` could do on its own.
    """
    d, y = c.dom, c.goal
    bank = c.state(s, j)
    prev = {frozenset(c.state(s - 1, k)) for k in range(c.nn.get(s - 1, 0))}
    pool = pool if pool is not None else (c.pool or [])
    print(f'  state S {s} {j}: {len(bank)} wires; level-{s - 1} table holds {len(prev)} state(s); '
          f'pool {len(pool)} code(s)')
    tally = {'listed': 0, 'over budget': 0, 'no cover': 0, 'scr': 0, 'cut hint': 0, 'foundH': 0, 'unexplained': 0}
    missing = []
    for _rest, nb in predecessors(d, bank):
        if frozenset(nb) in prev:
            tally['listed'] += 1
        elif len(nb) > s:
            tally['over budget'] += 1
        else:
            why = (hints.dead(s - 1, nb, scr) if hints is not None
                   else ('scr' if scr(d, y, s - 1, pool, nb) else None))
            if why is None:
                tally['unexplained'] += 1
                missing.append(nb)
            else:
                tally[why] += 1
    print('  ' + ', '.join(f'{k}: {v}' for k, v in tally.items()))
    for nb in missing[:6]:
        print('    not accounted for: ' + ', '.join(hex(w) for w in nb))
    return tally['unexplained'] == 0


def check_all(c, hints=None):
    """Every state of every level, not just the deepest: the whole `checked` obligation that `bar` discharges."""
    bad, total = [], 0
    for s in sorted(c.nn):
        for j in range(c.nn[s]):
            total += 1
            if not check(c, s, j, hints=hints):
                bad.append((s, j))
    print(f'  {total - len(bad)}/{total} states fully accounted for'
          + ('' if not bad else f'; unaccounted: {bad[:8]}'))
    return not bad


def main(argv):
    path = argv[0] if argv else ''
    if not os.path.isabs(path) and not os.path.exists(path):
        path = os.path.join(decode.CLONE, 'lean', 'PEqualNP', 'Outside', path)
    if not os.path.exists(path):
        print(f'no such file: {path}', file=sys.stderr)
        return 2
    src = open(path, 'r', errors='ignore').read()
    ns = argv[1][2:] if len(argv) > 1 and argv[1].startswith('S_') else (argv[1] if len(argv) > 1 else '')
    try:
        c = decode.Cert(src, ns)
    except KeyError:
        print(f'no S_{ns} namespace', file=sys.stderr)
        return 2
    levels = sorted(c.nn)
    s = int(argv[2]) if len(argv) > 2 else levels[-1]
    j = int(argv[3]) if len(argv) > 3 else 0
    print(f'{os.path.basename(path)} S_{ns}: dom {bin(c.dom).count("1")} cells, levels {levels}')
    return 0 if check(c, s, j) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
