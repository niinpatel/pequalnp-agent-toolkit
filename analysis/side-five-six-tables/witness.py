#!/usr/bin/env python3
"""witness.py <gap id> [--no-compile] [--localcheck] -- build, verify and emit a Lean witness for a side-table unit.

The shape it handles (both met on 2026-11-29, all of them "within budget" units):

    ∃ C, Monotone2 C ∧ NestedCover.ReadsBack k C ∧ C.size ≤ s ∧ Represents (fun i j : Fin n => Nat.testBit N (n*i+j)) C

with `Monotone2` replaced by `FanInTwo` on some units.  Semantics that matter (PEqualNP/Defs/Represents.lean):
`Represents A C` only asks `C.eval (oneEach u v) = A u v`, and `oneEach u v` is the n row bits of u followed by the
n column bits of v -- so the circuit only has to be right on the n*n one-row-one-column inputs, everywhere else it
may be wrong.  That is what makes these units small enough to finish: a union of rectangles A x B, where a rectangle
costs |A|+|B|-1 gates, chained with ORs, already provides all the freedom needed.

Cost model: row/col unions are shared OR chains, so the total is
    union_gates(rows) + union_gates(cols) + #rectangles + (#rectangles - 1).
`union_gates` builds the needed unions from singletons (free) in increasing size, each costing |U| minus the largest
already-built subset of U.  The cover DP alone minimises the *unshared* sum, which can be one gate worse than the
shared optimum (L-meta-70124: DP cover 14 gates, shared optimum 13), so several covers are evaluated and the best kept.

Options: --no-compile (emit + simulate only), --localcheck (run $PNP_TOOLS/localcheck.sh afterwards), --out PATH
(dry run to a scratch file), --force (overwrite an existing step file), --max-cells N (raise the exact-DP cap above
18 ones, at a real cost in time).

Exit codes: 0 witness emitted (and compiled unless --no-compile), 2 nothing within budget found, 3 verification
failed, 4 refusing to overwrite a step file (pass --force or --out).
"""
import json, os, re, subprocess, sys

# Paths come from the $PNP_* constants (automation/tools/pnp_config.sh); the fallbacks below are only a guess for a
# single-directory setup, so export PNP_RUN / PNP_CLONE (or source pnp_config.sh) when yours differ.
ROOT = os.environ.get('PNP_RUN') or os.path.expanduser('~/pequalnp-agent-toolkit')
CLONE = os.environ.get('PNP_CLONE') or os.path.join(ROOT, 'pequalnp-proofs')

def table(n, N):
    return [[(N >> (n*i + j)) & 1 for j in range(n)] for i in range(n)]

def rect_options(T, n):
    opts = {}
    for am in range(1, 1 << n):
        A = [i for i in range(n) if (am >> i) & 1]
        for bm in range(1, 1 << n):
            B = [j for j in range(n) if (bm >> j) & 1]
            if all(T[i][j] for i in A for j in B):
                m = frozenset((i, j) for i in A for j in B)
                c = len(A) + len(B) - 1
                if m not in opts or c < opts[m][0]:
                    opts[m] = (c, (tuple(A), tuple(B)))
    return opts

def greedy_cover(T, n, ban=()):
    """greedy rectangle cover: repeatedly take the rectangle with the best new-cells-per-gate ratio."""
    opts = rect_options(T, n)
    left = frozenset((i, j) for i in range(n) for j in range(n) if T[i][j])
    seq = []
    while left:
        best = None
        for m, (cm, ab) in opts.items():
            if ab in ban:
                continue
            gain = len(m & left)
            if not gain:
                continue
            score = gain / cm
            if best is None or score > best[0]:
                best = (score, cm, ab, m)
        if best is None:
            return None
        _, _, ab, m = best
        seq.append(ab); left = left - m
    return seq

def greedy_shared_cover(T, n):
    """greedy cover that scores a candidate by new cells per *shared* gate it adds -- the cover that wins on the
    real cost model, unlike the plain ratio greedy (L-meta-67042: ratio greedy 22 gates, this 18)."""
    opts = rect_options(T, n)
    left = frozenset((i, j) for i in range(n) for j in range(n) if T[i][j])
    seq = []
    while left:
        best = None
        for m, (cm, ab) in opts.items():
            gain = len(m & left)
            if not gain:
                continue
            step = total_cost(seq + [ab], n) - (total_cost(seq, n) if seq else 0)
            score = gain / max(step, 1)
            if best is None or score > best[0]:
                best = (score, ab, m)
        if best is None:
            return None
        seq.append(best[1]); left = left - best[2]
    return seq

def dp_cover(T, n, ban=()):
    """exact minimum of the *unshared* rectangle sum by a shortest-path DP over covered-cell masks."""
    opts = rect_options(T, n)
    cells = [(i, j) for i in range(n) for j in range(n) if T[i][j]]
    idx = {c: k for k, c in enumerate(cells)}
    rects = []
    for m, (cm, ab) in opts.items():
        if ab in ban:
            continue
        bits = 0
        for (i, j) in m:
            bits |= 1 << idx[(i, j)]
        rects.append((bits, cm, ab))
    full = (1 << len(cells)) - 1
    dist = {0: (0, [])}
    changed = True
    while changed:
        changed = False
        for mask in list(dist):
            c, seq = dist[mask]
            for bits, cm, ab in rects:
                nm = mask | bits
                if nm == mask:
                    continue
                if nm not in dist or dist[nm][0] > c + cm:
                    dist[nm] = (c + cm, seq + [ab]); changed = True
        if len(dist) > 400000:
            return None
    return dist[full][1] if full in dist else None

def covers(T, n, max_cells=18):
    """candidate covers: the exact DP cover and the DP re-run with one of its rectangles forbidden.

    The DP keeps a state per covered-cell subset, so it is exact up to ~18 ones (2**18 states); above that use
    --max-cells at your own cost, or read the cover off the DP by hand."""
    out = []
    ones = sum(1 for i in range(n) for j in range(n) if T[i][j])
    base = dp_cover(T, n) if ones <= max_cells else None
    if base:
        out.append(base)
        for ab in base[:3]:
            alt = dp_cover(T, n, ban=(ab,))
            if alt and alt not in out:
                out.append(alt)
    for greedy in (greedy_shared_cover(T, n), greedy_cover(T, n)):
        if greedy and greedy not in out:
            out.append(greedy)
    return out

def union_cost(unions, n):
    built = {frozenset([i]) for i in range(n)}
    cost = 0
    for U in sorted(unions, key=len):
        U = frozenset(U)
        if U in built or len(U) <= 1:
            continue
        best = max((len(b) for b in built if b <= U), default=0)
        cost += len(U) - best
        built.add(U)
    return cost

def total_cost(seq, n):
    rows = {ab[0] for ab in seq}
    cols = {ab[1] for ab in seq}
    return union_cost(rows, n) + union_cost(cols, n) + len(seq) + (len(seq) - 1)

def emit(seq, n, N, budget, gid):
    """build the circuit; unions are shared, so they are built in increasing size and reuse the largest built subset."""
    G, wire = [], {}
    def gate(op, ins):
        app = (op, ins); G.append(app); return 2 * n + len(G) - 1
    built = {}                      # frozenset of indices -> wire
    for i in range(n):
        built[frozenset([i])] = i               # rows
        built[frozenset([n + i])] = n + i       # cols
    def union_wire(U):
        U = frozenset(U)
        if U in built:
            return built[U]
        sub = max((b for b in built if b <= U), key=len)
        cur = built[sub]
        for x in sorted(U - sub):
            cur = gate('or', [cur, x])
        built[U] = cur
        return cur
    rows = {frozenset(ab[0]) for ab in seq}
    cols = {frozenset(n + j for j in ab[1]) for ab in seq}
    for U in sorted(rows | cols, key=len):   # increasing size keeps the sharing
        union_wire(U)
    terms = []
    for A, B in seq:
        a = union_wire(frozenset(A)); b = union_wire(frozenset(n + j for j in B))
        terms.append(gate('and', [a, b]))
    cur = terms[0]
    for t in terms[1:]:
        cur = gate('or', [cur, t])
    return G, cur

def simulate(G, out, n, T):
    def ev(bits):
        w = list(bits)
        for op, ins in G:
            vs = [w[i] if i < len(w) else False for i in ins]
            w.append(all(vs) if op == 'and' else any(vs))
        return w[out] if out < len(w) else False
    bad = [(i, j) for i in range(n) for j in range(n)
           if ev([i == a for a in range(n)] + [j == b for b in range(n)]) != bool(T[i][j])]
    return bad

def lean_file(gid, G, out, n, N, budget, pred, reads):
    gl = "[" + ", ".join("⟨GateOp.%s, [%s]⟩" % (op, ", ".join(map(str, ins))) for op, ins in G) + "]"
    cases = " | ".join(["rfl"] * len(G))
    mod = 'PEqualNP.Outside.' + gid.replace('-', '_')
    fan = 'FanInTwo' if pred == 'FanInTwo' else 'Monotone2'
    rep = ('PEqualNP.Represents.Represents (fun (i : Fin %d) (j : Fin %d) => Nat.testBit %d (%d * i.val + j.val)) C'
           % (n, n, N, n))
    return f'''import PEqualNP.Defs

namespace {mod}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨{gl}, {out}⟩

theorem fan : PEqualNP.MetaComplexity.{fan} C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {cases} <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack {reads} C := by
  decide

theorem sz : C.size ≤ {budget} := by
  decide

theorem rep : {rep} := by
  decide

end {mod}

theorem {mod} :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.{fan} C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack {reads} C ∧
    C.size ≤ {budget} ∧
    {rep} :=
  ⟨{mod}.C, {mod}.fan, {mod}.back, {mod}.sz, {mod}.rep⟩
'''

def main():
    if len(sys.argv) < 2:
        print(__doc__); return 2
    gid = sys.argv[1]
    g = json.load(open(os.path.join(CLONE, '.pnp', gid + '.json'))); g = g.get('gap', g)
    stmt = g['statement']
    N = int(re.search(r'Nat\.testBit (\d+)', stmt).group(1))
    budget = int(re.search(r'C\.size ≤ (\d+)', stmt).group(1))
    reads = int(re.search(r'ReadsBack (\d+)', stmt).group(1))
    pred = 'FanInTwo' if 'FanInTwo' in stmt else 'Monotone2'
    n = reads // 2
    if 'PEqualNP.Represents.Represents' not in stmt or '∃ j' in stmt:
        print('this is not the plain single-Represents shape; handle it by hand'); return 2
    T = table(n, N)
    ones = sum(map(sum, T))
    print('%s: %dx%d table %d, %d ones, budget %d, %s, ReadsBack %d' % (gid, n, n, N, ones, budget, pred, reads))
    best = None
    max_cells = 18
    if '--max-cells' in sys.argv:
        max_cells = int(sys.argv[sys.argv.index('--max-cells') + 1])
    if sum(map(sum, T)) > max_cells:
        print('note: %d ones is above the exact-DP cap %d, using greedy covers only' % (sum(map(sum, T)), max_cells))
    for seq in covers(T, n, max_cells):
        c = total_cost(seq, n)
        if best is None or c < best[0]:
            best = (c, seq)
    if best is None:
        print('no rectangle cover found'); return 2
    cost, seq = best
    print('best cover (%d gates): %s' % (cost, seq))
    if cost > budget:
        print('nothing within budget: best %d > %d' % (cost, budget)); return 2
    G, out = emit(seq, n, N, budget, gid)
    bad = simulate(G, out, n, T)
    ok_back = all(all(k < 2 * n + idx for k in ins) for idx, (op, ins) in enumerate(G))
    print('circuit: %d gates, output wire %d, mismatches %d, reads-back %s' % (len(G), out, len(bad), ok_back))
    if bad or not ok_back or len(G) > budget:
        print('FAILED verification'); return 3
    path = os.path.join(CLONE, g['file'])
    if '--out' in sys.argv:
        path = sys.argv[sys.argv.index('--out') + 1]
    elif os.path.exists(path) and '--force' not in sys.argv:
        print('refusing to overwrite %s (pass --force, or --out PATH)' % path); return 4
    open(path, 'w').write(lean_file(gid, G, out, n, N, budget, pred, reads))
    print('wrote', path)
    if '--no-compile' in sys.argv:
        return 0
    env = dict(os.environ)
    env['XDG_CACHE_HOME'] = os.environ.get('PNP_CACHE') or os.path.join(os.path.expanduser('~'), '.cache')
    r = subprocess.run(['lake', 'env', 'lean', g['file']], cwd=os.path.join(CLONE, 'lean'),
                       capture_output=True, text=True, env=env, timeout=1200)
    print('lean exit', r.returncode)
    print((r.stdout + r.stderr)[:1500])
    return 0 if r.returncode == 0 else 3

if __name__ == '__main__':
    sys.exit(main())
