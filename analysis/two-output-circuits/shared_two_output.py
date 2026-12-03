#!/usr/bin/env python3
"""Emit and verify the cheapest common-factor circuit for a shared two-output target.

The desk posts a pair of units over the ten edges of K5 in the three-colourability family: "produce a
circuit of at most 22 gates with one wire answering three-colourability of the 5-vertex graph and another
answering it for the graph on vertices 0..3" (`L-meta-90268`), and the refutation twin of the same pair.
Both ask about one circuit carrying two functions, so the price is the shared cost.

The two functions, over inputs x0..x9:

  g = not (x0 x1 x2 x4 x5 x7)                                  (one 6-literal monomial, negated)
  f = not (m1 or m2 or m3 or m4 or m5)                          (five such monomials, negated)

with m1 = {0,1,2,4,5,7}, m2 = {0,1,3,4,6,8}, m3 = {0,2,3,5,6,9}, m4 = {1,2,3,7,8,9},
m5 = {4,5,6,7,8,9} - the ten variables are the 3-subsets of {1..5} and m_i is the six containing i, so each
variable lies in exactly three monomials and each pair of monomials shares exactly three.

`factor_cost.py` prices this in the common-factor family: a sum-of-products, with common literal subsets
factored out of groups of terms, recursively, and the two negations counted. The optimum there is 22 gates
for `M = m1 or ... or m5` and 24 for the pair (two more for the negations), so the posted bound of 22 is two
gates inside the family: it needs a construction this script does not reach. This script emits the 24-gate
circuit the family does give and checks it on all 1024 input words, so the number is a construction and not
an estimate.

Usage: shared_two_output.py [--gates]
Exit codes: 0 the emitted circuit verifies, 1 it does not.
"""
import itertools
import sys

NV = 10
MONO = [{0, 1, 2, 4, 5, 7}, {0, 1, 3, 4, 6, 8}, {0, 2, 3, 5, 6, 9},
        {1, 2, 3, 7, 8, 9}, {4, 5, 6, 7, 8, 9}]


def truth(monomials):
    """The 1024-bit truth table of `not (or of the monomials)` over x0..x9, bit r for input word r."""
    t = 0
    for r in range(1 << NV):
        on = [bool((r >> i) & 1) for i in range(NV)]
        t |= int(not any(all(on[i] for i in m) for m in monomials)) << r
    return t


class Build:
    """Gate list over wires 0..9 = inputs; each gate appends one wire."""

    def __init__(self):
        self.gates = []

    def wire(self, op, a, b=None):
        self.gates.append((op, a) if b is None else (op, a, b))
        return NV + len(self.gates) - 1


def price(terms):
    """Cheapest common-factor build of `or of terms` (terms are frozensets of variables).

    Returns (cost, wire-of-the-OR) after emitting the gates, or (cost, None) while only pricing.
    """
    terms = tuple(sorted({frozenset(t) for t in terms if t}, key=lambda s: (len(s), sorted(s))))
    if not terms:
        return 0, None
    best = (sum(len(p) - 1 for p in terms) + len(terms) - 1, None)
    k = len(terms)
    for r in range(2, k + 1):
        for S in itertools.combinations(range(k), r):
            common = frozenset.intersection(*[terms[i] for i in S])
            if not common:
                continue
            rest = [terms[i] - common for i in S]
            other = [terms[i] for i in range(k) if i not in S]
            c_rest, _ = price(rest)
            c_other, _ = price(other)
            c = (len(common) - 1) + c_rest + 1 + c_other + (1 if other else 0)
            if c < best[0]:
                best = (c, (common, tuple(sorted(rest)), tuple(sorted(other))))
    return best


def emit_terms(b, terms):
    """Emit gates building `or of terms`; return the wire holding it."""
    terms = tuple(sorted({frozenset(t) for t in terms if t}, key=lambda s: (len(s), sorted(s))))
    cost, plan = price(terms)
    if not terms:
        raise ValueError('empty term list')
    if plan is None:                                    # plain chain
        wires = []
        for p in terms:
            w = sorted(p)[0]
            for v in sorted(p)[1:]:
                w = b.wire('and', w, v)
            wires.append(w)
        w = wires[0]
        for x in wires[1:]:
            w = b.wire('or', w, x)
        return w
    common, rest, other = plan
    cw = sorted(common)[0]
    for v in sorted(common)[1:]:
        cw = b.wire('and', cw, v)
    inner = emit_terms(b, [frozenset(x) for x in rest])
    w = b.wire('and', cw, inner)
    if other:
        ow = emit_terms(b, [frozenset(x) for x in other])
        w = b.wire('or', w, ow)
    return w


def tables(b):
    """The 1024-bit truth table of every wire of the emitted circuit."""
    tabs = [sum(1 << r for r in range(1 << NV) if (r >> i) & 1) for i in range(NV)]
    for gate in b.gates:
        a = tabs[gate[1]]
        if gate[0] == 'and':
            tabs.append(a & tabs[gate[2]])
        elif gate[0] == 'or':
            tabs.append(a | tabs[gate[2]])
        else:
            tabs.append(((1 << (1 << NV)) - 1) ^ a)
    return tabs


def main():
    want = '--gates' in sys.argv
    b = Build()
    w = sorted(MONO[0])[0]
    for v in sorted(MONO[0])[1:]:
        w = b.wire('and', w, v)                            # m1: five gates, kept as a wire for g
    m1wire = w
    rest = emit_terms(b, [frozenset(m) for m in MONO[1:]])
    big = b.wire('or', m1wire, rest)                       # M = m1 or m2 or ... or m5
    f = b.wire('not', big)
    g = b.wire('not', m1wire)
    tabs = tables(b)
    ok = tabs[f] == truth(MONO) and tabs[g] == truth([MONO[0]])
    print(f'gates={len(b.gates)} f-wire={f} g-wire={g} '
          f'verifies_on_all_{1 << NV}_words={ok}')
    if want:
        print('gates:', b.gates)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
