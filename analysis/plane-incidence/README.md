# The plane of order 3 family: where the posted leaves sit in the merged reduction tree

Checked on 2026-11-29. Everything below was read or measured in the clone at upstream main
`02c7b9d`-era state; no desk traffic was used to obtain it.

## 1. The object and the number

Points and lines are both `Fin 13`; `p` is incident to `l` when `(p + l) % 13 ∈ {0, 1, 3, 9}`. The function
accepts an assignment of 13 point bits and 13 line bits when some incident pair is set, and every posted
lower-bound leaf speaks about a *monotone* fan-in-two circuit (`Monotone2`, `NestedCover.ReadsBack 26`) on
26 inputs.

The standard construction is: for each of the 13 lines, an OR over its 4 points (3 gates) AND the line bit
(1 gate) — 52 gates — then an OR over the 13 line terms (12 gates). Total `52 + 13 - 1 = 64`. So 64 is an
upper bound for the function, and the family's posts ask for `63 ≤ size` or `64 ≤ size` under hypotheses that
weaken the function requirement.

## 2. The three leaves worked tonight, and what is already on main

| unit | statement (short) | what main already gives |
|---|---|---|
| L-meta-8217 (61 pts) | two wires `w1 ≠ w2` that both accept every incident pair, both reject every quadrangle, and disagree on some quadrangle ⇒ `63 ≤ C.size` | `R_meta_8217_1.lean` proves exactly this statement from two sub-cases: both wires are AND gates (`ReadTwo.isAnd`) or both are OR gates (`ReadTwo.isOr`). Neither sub-case is on main. |
| L-meta-2057 (139 pts) | `¬ ∃ C, Monotone2 C ∧ C.size ≤ 63 ∧` accepts all incident inputs `∧` rejects `(S, non-neighbours of S)` for every `|S| ≤ 3` | the closest merged bound is `L_meta_2059.lean`: `64 ≤ C.size` given accept-incident, reject every quadrangle (4 points, at most 2 per line), and *no pair of AND gates inside one cone* (`¬∃ i j, … ∧ InCone 26 C i j`). |
| L-meta-17918 (earlier tonight) | extremal uniqueness of the 64-gate configuration | siblings/parents (`17916/17920/17922/5210/5206/5208/2071`) all unmerged |

`L_meta_4219.lean` (40 lines) is the single-gate twin of 8217: a *list of at most two wire indices* whose AND
accepts every incident pair and rejects every `|S| ≤ 3` input gives `63 ≤ C.size`. `R_meta_1988_1.lean` and
`R_meta_1990_1.lean` show the shape of the case merges: split on "the wires are all inputs" vs "some wire is a
gate", and on "the circuit has a NOT gate" vs "it has none". Those files are pure case assembly: every leaf
they assume is still open.

## 3. What a proof of the two leaves therefore needs

For **2057** (no ≤ 63-gate monotone circuit with the accept/reject property) the two substeps that are not on
main are

1. *quadrangle rejection from the posted rejection*: the poster's hypothesis rejects `(S, miss S)` only for
   `|S| ≤ 3`, while every merged `64 ≤ size` bound consumes the quadrangle version (`|S| = 4` with at most two
   points of `S` on a line). Note `miss` is antitone in `S`, so monotonicity alone does not carry the
   rejection from a 3-set to a 4-set — this is a real combinatorial step, not a rewrite;
2. *cone cleaning*: turning an arbitrary monotone circuit into one with no AND–AND pair inside a cone without
   increasing its size and without changing the evaluated function on the inputs the statement constrains.

For **8217** the two substeps are the both-AND and both-OR cases of `R_meta_8217_1`; each keeps the two-wire
hypotheses and adds the gate type of both wires, which is what makes the counting argument local.

Both are smaller statements than the parents, and both are stated verbatim in the merged reduction files, so
they can be posted as units without new prose: the statements are the `hHasAnd` / `hBothOr` arguments of
`R_meta_8217_1`, and the two steps in section 3.1 for 2057 can be cut the same way.

## 3a. The restricted-support form costs 44, not 64

Some leaves post the function on a *restricted* support: on `26` inputs the statement lists the 21 wires
`2,4,5,6,7,8,10,11,12,14,…,25`, that is the 9 points outside `D` and the 12 nonzero lines. Both exclusions are
forced by the function itself — a point of `D` is rejected by the `∉ D` conjunct, and line `0` is exactly `D`,
so it holds no point the disjunction can use. So the object is the incidence graph `AG(2,3)`: 9 points, 12
lines, 36 flags, every point on 4 lines and every line on 3 points.

Point form on that support: for each of the 9 points, OR its 4 lines (3 gates) and AND with its point bit
(1 gate), then OR the 9 terms (8 gates). Total `36 + 8 = 44`, `Monotone2`, checked on all `2^21` assignments of
the used inputs with 0 mismatches. The line form gives `36 + 12 - 1 = 47`, and the 26-input count above (64)
overcounts a restricted leaf by the 3 excluded points and the 1 excluded line. A posted bound of 43 for this
support therefore sits one gate below a construction that exists, which is the shape that needs a *monotone*
lower bound (section 5 of `analysis/desk-work-guidance/`) rather than a search.

## 4. Why this is not a one-hour unit

The family's leaf files are 1000–5000 lines each, and each leaf is a genuine counting argument over the
13-point plane (the `PG23` vertex-cover machinery of `L_meta_17503.lean` is 4403 lines). Reading the reduction
tree costs an hour; closing a leaf is a research-sized session. The honest release for a leaf that a worker
cannot finish is `missing_lemma`, naming the substep above.

## 5. The two-wire leaf `L-meta-17675`: what main already carries (measured 2026-12-03)

The leaf states: for a `Monotone2` circuit that `ReadsBack 26`, has no AND–AND pair inside a cone
(`EdgeOwnership.InCone 26`), and has two wires `x6`, `x7` that both accept every one of the 52 incident
`{point, line}` inputs, that never both accept a pair of legal 2-sets whose union is legal
(`x2 = IsFree ∧ |right| ≤ 3 ∧` the two cone-wise `≤ 2` counts), and that each accept some legal input of size
`≤ 2`, with `gateAt C (C.size - 1).op = and`: then `63 ≤ C.size`.

Counts over `lean/PEqualNP/Outside/` at that state (96,172 files): 310 use `singerLines3`, 294 conclude
`(63 : ℕ) ≤`, 146 conclude `(64 : ℕ) ≤`. Of the 111 merged files carrying this leaf's distinctive last-gate
hypothesis `gateAt C (C.size - 1).op = and`, **none is an `L_` unit** — the only `L_` file with that hypothesis is
the leaf's own open skeleton. So no merged proof takes a superset of these hypotheses.

What is merged for the leaf are checked cuts, not the leaf: `R_meta_17675_1` (328 lines), `_2` (146), `_3` (47)
and `_65` (11). The short one is the useful map: it splits on `x6 < 50` versus `x6 ≥ 50` and is pure case
assembly, so the leaf's content sits in those two cases, and neither is on main.

The closest merged bound is `L_meta_2059` (1474 lines): `64 ≤ C.size` from the `C.eval`-level property (accept
every incident pair, reject every 4-set with at most two points per line) **plus** the same `InCone` hypothesis.
Its hypotheses are not implied by the two-wire ones — a wire's acceptance is not the circuit's output — so it
does not close this leaf, and `63 ≤ C.size` would follow from it by `omega` only after that bridge exists. That
bridge is the `missing_lemma` such a release should name.
