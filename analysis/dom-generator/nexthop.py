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

    Yields (bank_without_the_gate_result, new_bank) pairs: the `kept` variants drop zero, one or both operands,
    which is what lets a bank stay within the level's wire budget.
    """
    seen = set()
    bank = list(dict.fromkeys(w & d for w in bank))
    for i, u in enumerate(bank):
        rest = bank[:i] + bank[i + 1:]
        # NOT: u = neg v, put v back
        v = neg(d, u)
        for keep in (False, True):
            nb = ([v] if not keep else [v, u]) + rest
            key = frozenset(nb)
            if not const(d, v) and key not in seen:
                seen.add(key)
                yield rest, [w & d for w in nb]
        # AND/OR: u = a op b with a, b in the smaller bank
        for j, a in enumerate(rest):
            for b in rest[j:]:
                for op in (conj, disj):
                    if op(d, a, b) != u:
                        continue
                    for drop_a in (False, True):
                        for drop_b in (False, True):
                            nb = ([a] if not drop_a else []) + ([b] if not drop_b else []) + rest
                            key = frozenset(nb)
                            if key in seen:
                                continue
                            seen.add(key)
                            yield rest, [w & d for w in nb]


def check(c, s, j, pool=None):
    """Every predecessor of a listed state must be either listed itself, or refuted by the framework's own rules."""
    d, y = c.dom, c.goal
    bank = c.state(s, j)
    prev = {frozenset(c.state(s - 1, k)) for k in range(c.nn.get(s - 1, 0))}
    pool = pool if pool is not None else (c.pool or [])
    print(f'  state S {s} {j}: {len(bank)} wires; level-{s - 1} table holds {len(prev)} state(s); '
          f'pool {len(pool)} code(s)')
    tally = {'listed': 0, 'over budget': 0, 'scr': 0, 'unexplained': 0}
    missing = []
    for _rest, nb in predecessors(d, bank):
        if frozenset(nb) in prev:
            tally['listed'] += 1
        elif len(nb) > s:
            tally['over budget'] += 1
        elif scr(d, y, s - 1, pool, nb):
            tally['scr'] += 1
        else:
            tally['unexplained'] += 1
            missing.append(nb)
    print('  ' + ', '.join(f'{k}: {v}' for k, v in tally.items()))
    for nb in missing[:6]:
        print('    not accounted for: ' + ', '.join(hex(w) for w in nb))
    return tally['unexplained'] == 0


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
