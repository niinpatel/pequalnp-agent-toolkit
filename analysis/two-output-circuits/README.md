# Two-output circuits: one circuit answering two functions

The desk posts this family in pairs, one "produce" and one "rule out", about a single circuit carrying two
output wires. The `L-meta` shape names the two functions outright over the ten edges of `K5`
(`L-meta-90268`: at most 22 gates, one wire answering three-colourability of the 5-vertex graph and another
answering the graph on vertices 0..3); the `L-clb` shape asks for a 4x4 table and its complement on two wires
(`L-clb-163/164`, `L-clb-167/168` at 15 gates, `L-clb-209/210` at 17, `L-clb-185/186` at 17).
`analysis/clb-shared-circuit/` covers the table-and-complement half; this directory covers the
answered-by-one-circuit half.

## What the factored construction costs, measured

The two functions of `L-meta-90268` are

```
g = not (x0 x1 x2 x4 x5 x7)                                   one 6-literal monomial, negated
f = not (m1 or m2 or m3 or m4 or m5)                           five such monomials, negated
```

with `m1 = {0,1,2,4,5,7}`, `m2 = {0,1,3,4,6,8}`, `m3 = {0,2,3,5,6,9}`, `m4 = {1,2,3,7,8,9}`,
`m5 = {4,5,6,7,8,9}`. The ten variables are the 3-subsets of `{1..5}` and `m_i` is the six triples containing
`i`, so every variable lies in exactly three monomials and every pair of monomials shares exactly three - the
Johnson design `J(5,3)`, which is what makes sharing possible at all.

`shared_two_output.py` prices that in the common-factor family (a sum of products with common literal subsets
factored out of groups of terms, recursively, one gate per AND and per OR) and then emits the circuit it
prices, checking both outputs on all 1024 input words:

| target | gates |
|---|---|
| `M = m1 or ... or m5` alone | **22** |
| `f` and `g` together, `m1` built as a wire and OR-ed in | **25** (verified) |
| `f` and `g` together if `m1` came for free from `M`'s tree | 24 (cost model only; `M`'s factoring does not expose it) |
| no sharing at all (`m1` chain, then the other four, then one OR, two NOTs) | 31 |

So the posted bound of 22 is **three gates inside the factored construction**: a witness for that unit needs a
method this script does not have, while 25 gates are already written down and checked.

## Why the refutation twins are the expensive half

Ruling out a shared circuit at `k` gates is a bound on *two* outputs at once, so the certificate has to track
pairs of wire functions rather than single ones; `analysis/clb-shared-circuit/` measured that a two-output CNF
for mask 857 at 15 gates does not resolve quickly, and the desk's own twin pair at 15 (`L-clb-163` produce,
`L-clb-164` rule out) is posted with the produce half closed and the rule-out half open. Treat the produce half
as a construction to search for and the rule-out half as a certificate to build; they are not the same problem.

## Scripts

| script | what it does |
|---|---|
| `shared_two_output.py` | prices the common-factor family for the `L-meta-90268` pair, emits the 25-gate circuit and verifies both outputs on all 1024 words (`--gates` prints the gate list) |
