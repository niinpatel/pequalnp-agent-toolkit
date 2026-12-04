#!/usr/bin/env python3
"""Uniform templates of width two over 1..4 vertices: the delay-line arithmetic behind eleven rules.

Simulates PEqualNP.UniformTemplate exactly (E, eq, lt, and, or, ex, not, prev; a run of
`rules.length * n ^ r` rounds; the answer is "the last rule's relation is full"), then

  * checks the eleven-rule template that is merged (L_meta_115564, L_meta_115651) on all 75 graphs
    with 1..4 vertices, and
  * prints, for the delay-line shape, the answer on the four complete graphs against the round
    count, which is what decides whether a list of that shape can be right.

Usage: delayline.py            print the table and the eleven-rule check
       delayline.py --quiet   print nothing, exit 1 if the eleven-rule template failed
Exit codes: 0 the eleven-rule template is right on 1..4 vertices; 1 it is not.
No desk traffic, writes nothing.
"""

def dig(n, t, a):
    return (t // n ** (a - 1)) % n

def setDig(n, t, a, v):
    return t - dig(n, t, a) * n ** (a - 1) + v * n ** (a - 1)

def pairIdx(u, v):
    lo, hi = min(u, v), max(u, v)
    return hi * (hi - 1) // 2 + lo

def adj(m, u, v):
    return u != v and (m >> pairIdx(u, v)) & 1 == 1

def maskOf(N, p):
    acc = 0
    for t in range(N):
        if p(t):
            acc |= 1 << t
    return acc

def getRel(l, i):
    return l[i - 1] if 1 <= i <= len(l) else 0

def evalRule(n, m, prv, cur, rl):
    k = rl[0]
    if k == "E":
        return maskOf(n * n, lambda t: adj(m, dig(n, t, rl[1]), dig(n, t, rl[2])))
    if k == "eq":
        return maskOf(n * n, lambda t: dig(n, t, rl[1]) == dig(n, t, rl[2]))
    if k == "lt":
        return maskOf(n * n, lambda t: dig(n, t, rl[1]) < dig(n, t, rl[2]))
    if k == "and":
        return getRel(cur, rl[1]) & getRel(cur, rl[2])
    if k == "or":
        return getRel(cur, rl[1]) | getRel(cur, rl[2])
    if k == "not":
        return (1 << (n * n)) - 1 ^ getRel(cur, rl[1])
    if k == "ex":
        a, i = rl[1], rl[2]
        w = getRel(cur, i)
        return maskOf(n * n, lambda t: any((w >> setDig(n, t, a, v)) & 1 for v in range(n)))
    if k == "prev":
        return getRel(prv, rl[1])
    raise ValueError(rl)

def answer(n, rules):
    """the template's answer on every graph on n vertices is fixed by (n, m); m is the pair mask"""
    return lambda m: _answer(n, m, rules)

def _answer(n, m, rules):
    L = len(rules)
    full = (1 << (n * n)) - 1
    prv = [0] * L
    seen = {}
    k = 0
    while k < L * n * n:
        cur = []
        for rl in rules:
            cur.append(evalRule(n, m, prv, cur, rl))
        k += 1
        if k == L * n * n:
            return cur[L - 1] == full
        st = tuple(cur)
        if st in seen:
            start = seen[st]
            per = k - start
            for _ in range((L * n * n - k) % per):
                prv = cur
                cur = []
                for rl in rules:
                    cur.append(evalRule(n, m, prv, cur, rl))
                k += 1
            return cur[L - 1] == full
        if st == prv:
            return cur[L - 1] == full
        seen[st] = k
        prv = cur
    return prv[L - 1] == full

def threeCol(n, m):
    for c in range(3 ** n):
        if all(not (u != v and adj(m, u, v) and dig(3, c, u + 1) == dig(3, c, v + 1))
               for u in range(n) for v in range(n)):
            return True
    return False

def failing(N, rules):
    """the first (n, m) with 1 <= n <= N where the template is wrong, or None"""
    for n in range(1, N + 1):
        for m in range(1 << (n * (n - 1) // 2)):
            if _answer(n, m, rules) != threeCol(n, m):
                return (n, m)
    return None

# the merged eleven-rule template: three rules build the reflexive closure A = E or eq, four carry
# the last relation four rounds back, and four project not (A and Q) over both variables
ELEVEN = [("E", 1, 2), ("eq", 1, 2), ("or", 1, 2), ("prev", 11), ("prev", 4), ("prev", 5),
          ("prev", 6), ("and", 3, 7), ("not", 8), ("ex", 1, 9), ("ex", 2, 10)]

def window(d, k):
    """the delay-line answer at round k: full exactly when k mod 2d lands in 1..d"""
    return 1 <= k % (2 * d) <= d

def main():
    import sys
    quiet = "--quiet" in sys.argv
    bad = failing(4, ELEVEN)
    if not quiet:
        print("eleven-rule template, first wrong graph on 1..4 vertices:", bad)
        print("delay-line shape: 3 rules for A = E or eq, d carriers, 4 to project, plus pad")
        print("  d   L   answer on K1,K2,K3,K4 (need True,True,True,False)")
    ok = bad is None
    for d in range(1, 7):
        for pad in range(3):
            L = 3 + d + 4 + pad
            if L > 13:
                continue
            pred = [window(d, L * n * n) for n in (1, 2, 3, 4)]
            good = pred == [True, True, True, False]
            ok = ok and not (good and L <= 10)
            if not quiet:
                print("  %d  %2d   %s%s" % (d, L, pred, "   WORKS" if good else ""))
    if not quiet:
        print("only d = 4, L = 11 satisfies the four complete graphs; every L <= 10 fails on K1, K2 or K3")
    return 0 if ok else 1

if __name__ == "__main__":
    raise SystemExit(main())
