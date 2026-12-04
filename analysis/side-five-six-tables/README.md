# Side tables: 5x5 and 6x6 bit tables as small circuits ("Represents" existence steps)

Shape (one posted unit per table, always an *existence* step, so a witness can be emitted):

```lean
∃ C : Circuit,
  Monotone2 C ∧                       -- or FanInTwo C
  NestedCover.ReadsBack 10 C ∧        -- bounded readback
  C.size ≤ 11 ∧
  Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235683 (5 * i.val + j.val)) C
```

Tool: `witness.py <gap id>` (this folder). It reads `$PNP_CLONE/.pnp/<id>.json`, computes a
rectangle cover of the ones of the table, builds a gate list, simulates it, and emits Lean.

## 1. The semantics that make these units finishable

`Represents A C` only asks `C.eval (oneEach u v) = A u v`, and `oneEach u v`
(`PEqualNP/Defs/Represents.lean`) is the `n` row bits of `u` followed by the `n` column bits of `v`.
So the circuit must be right on the `n*n` one-row-one-column inputs and may be anything elsewhere.
Two consequences:

- a rectangle `A × B` (all-ones block of the table) is computed by `OR` of the `|A|` row wires and
  `OR` of the `|B|` column wires, then `AND`; it costs `|A| + |B| - 1` gates, and the rows/columns
  used by several rectangles are shared;
- the whole circuit is a cover of the ones by rectangles, chained with `OR`s.

Cost model used by `witness.py` (`union_cost`, `total_cost`):

```
total = union_gates(rows) + union_gates(cols) + #rectangles + (#rectangles - 1)
```

`union_gates` builds the needed unions from the free singleton inputs in increasing size, each
costing `|U| - (largest already built subset of U)`. **Sharing can beat the cover-sum by one or more
gates**: `L-meta-70124` has a 4-rectangle cover whose unshared sum is 14, and the shared circuit is
13 — so the tool evaluates several covers (exact DP cover, the DP re-run with one rectangle
forbidden, and two greedy variants) and keeps the smallest *shared* cost.

The plain "new cells per gate" greedy is the wrong heuristic here: it prefers single cells and
destroys sharing. `L-meta-67042` is the example — ratio greedy 22 gates, sharing-aware greedy 18.

## 2. Results on every side-table unit cached in `.pnp` (2026-11-29)

`python3 witness.py <id> --no-compile` reproduces each line.

| unit | n | ones | bound | ReadBack | size found | outcome |
|---|---|---|---|---|---|---|
| `L-meta-63792` | 5 | 16 | 11 | 10 | **11** | proved, PR #68315 **merged** |
| `L-meta-70124` | 5 | 11 | 13 | 10 | **13** | proved, PR #72604 open (`FanInTwo`) |
| `L-meta-67042` | 6 | 22 | 20 | 12 | **18** | proved (19 was submitted in PR #71975; 18 needs the sharing-aware greedy) |
| `L-meta-66927` | 6 | 18 | 15 | 12 | **15** | the posted *refute* is **false** — released `statement_seems_false` |
| `L-meta-64062` | 5 | 8 | 10 | 10 | 11 | not reached by this construction (1 short) |
| `L-meta-64630` | 5 | 12 | 10 | 10 | 11 | not reached by this construction (1 short) |
| `L-meta-68881` | 6 | 11 | 11 | 12 | 12 | not reached by this construction (1 short) |

The three "not reached" rows are **not** lower bounds: they say the best rectangle cover found
(and the exact DP cover under the 18-cell cap) is one gate over budget. A different circuit shape
could still fit; the honest release reason is `exhausted` with the program sha256, not
`statement_seems_false`.

`L-meta-66927` is the interesting one: the unit was posted as a *refutation* step ("there is no
circuit of size 15 for table 66245966118"), and an explicit 15-gate monotone circuit exists
(0/36 mismatches, `ReadsBack 12`). It was posted publicly in discussions/67025 and released as
`statement_seems_false`.

## 3. Lane rules learned

- These units are the *emitter* lane: a witness plus `decide` closes them, no lemma needed.
- `C.size ≤ k` and `ReadsBack k` are both `decide`-able (the circuit is a literal list), and so is
  `Represents` (25 or 36 inputs). Only `Monotone2`/`FanInTwo` needs the `rcases … <;> simp` case
  split over the gate list — that pattern is mechanical; see `examples/L_meta_63792.lean`.
- Always emit exactly the gate count you can afford and keep one gate of slack for `ReadsBack`
  when the statement asks for `ReadsBack k` with `k` close to the size: readback counts gates that
  see an input on both sides, which a fan-in-two OR chain does not (that is why 63792 shows
  `ReadsBack 10` at size 11).

## 4. Workflow

```sh
id=L-meta-63792
python3 analysis/side-five-six-tables/witness.py $id            # emit into $PNP_CLONE + compile
python3 analysis/side-five-six-tables/witness.py $id --out /tmp/x.lean --no-compile   # dry run
$PNP_TOOLS/localcheck.sh $id                                    # project guard + checker
$PNP_TOOLS/submit.sh $id
```

`witness.py` refuses to overwrite an existing step file unless `--force` is given, so a dry run
cannot clobber a submitted proof. In a dry run, `--no-compile` skips `lake env lean`.

The exact DP inside `witness.py` keeps one state per covered-cell subset, so it is exact up to
about 18 ones (`--max-cells` raises the cap at a real cost in time: 22 ones did not finish in
4 minutes). Above the cap the two greedy covers are used, which is enough for all four proved
units above.

## 5. What did not work (kept so it is not retried)

- Trying to read these units as *lower bound* steps (`missing_lemma`): the statement is a plain
  existence statement; a lower bound is the opposite quantifier.
- Assuming the posted refute is right: `L-meta-66927` refuted that. A refute step whose count is
  one gate below an explicit witness is provably false, but here the count matched the witness,
  i.e. the statement itself was wrong.

## 6. The refute twins at a bound one above the true minimum (measured 2026-11-29)

`L-meta-76306` (posted as a *refute* step, solid, 33 points) asks for

```
¬ (∃ C, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 14 ∧ Represents (fun i j => Nat.testBit 21231567179 (6*i+j)) C)
```

The table has 12 ones (rows `110100 101000 000000 000001 100011 110010`). An exhaustive search over
*all* covers by all-ones rectangles (up to six rectangles, shared row/column unions counted with the
`union_gates` model of `witness.py`) gives a minimum of **15 gates**, so the rectangle-cover model is
one gate short of the bound and the positive twin (`L-meta-76305`, the same table at `size ≤ 14`)
looks false. The best cover found:

```
(0,)×(3,)  (1,)×(0,2)  (3,4)×(5,)  (0,5)×(0,1)  (4,5)×(0,4)
```

This is *not* a lower bound: `Represents` only constrains the 36 one-row-one-column inputs, so a
circuit may use non-rectangular intermediate wires (a wire with a false positive over a zero cell can
still be killed by a later AND), and no such circuit was ruled out here. Hence the release reason is
`missing_lemma` (the missing lemma is "the monotone minimum of this table is 15"), never
`statement_seems_false`, which would need an explicit 14-gate circuit.

Where the frontier actually is: merged `L_meta_68541` proves `size ≤ 13` impossible for a 6×6 table
by reducing it (its `RepInduced.induced` lemma: every row and column must be mixed, the restriction
to the rows/cols that keep a 1 is a smaller circuit) to the exhaustive `build`/`live` search of
`L_meta_67091` at bound 10. Proving this unit means re-parameterising that 2000-line reduction with
our table and running the kernel `decide` search at the reduced bound — hours of work, not a
side-table emit. Bound 14 for 6×6 is one above the fleet's best merged bound.

## 2026-11-29 night: L-meta-64141, table 18125922 (5x5, 9 ones) — a verified 13-gate circuit

The unit asks for `¬ ∃ C, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 12 ∧ Represents A C` where
`A i j = (18125922).testBit (5i+j)`. `Represents` (in `PEqualNP.Represents`) is only the 25 one-hot
inputs `oneEach u v`, so this is a search over 25 constraints, not 1024 rows — `side2.py` in this
directory generates it (`python3 side2.py 5 18125922 12 out.cnf`), with the `u`-variable source
encoding so the CNF stays linear (1296 vars, 25,413 clauses at 12 gates).

What is settled tonight:

- **13 gates suffice** (cadical, SAT): wires `10: y2∨y0, 11: x1∨y4, 12: y3∨y0, 13: x0∨y0,
  14: 13∨11, 15: x3∨10, 16: y1∨y4, 17: x1∨x3, 18: 17∧12, 19: 18∨x2, 20: 15∧19, 21: 16∧14,
  22: 21∨20`, replayed on all 25 inputs with 0 mismatches.
- 12 gates did not resolve in 10+ minutes at two seeds; 11 also open. The desk's claim is that 12 is
  impossible, and the table is a **forest** with 9 edges and minimum vertex cover 5, so the general
  forest bound `|E| + τ − 1 = 13` (note-1(b), `PEqualNP.MetaComplexity.L104`) predicts exactly the
  13 that the search found. So the statement of 64141 is almost certainly true, and the missing piece
  is a **bipartite** version of the forest bound: `L104` is stated for a `SimpleGraph` on `n` vertices
  with one input per vertex, while a side table has 5+5 inputs and `Represents` on `oneEach` pairs.
  A bipartite analogue of `ForestBound.claimQ` (or a reduction that turns a 5x5 table into the
  simple-graph setting) is what a worker needs to instantiate L104 here; nothing in
  `MetaComplexity/Helpers` mentions bipartite graphs (grep for `Bipartite` finds nothing).

## 6. The cover model is not the whole story: mixed row-and-column ORs

Table `2845780865` (6x6, 16 ones, the table of `L-meta-133912`) measures the gap:

| quantity | gates |
|---|---|
| best rectangle cover, exact DP with sharing (`witness.py`) | 18 |
| monotone minimum, proved both ways in `V_meta_124149__k16` | **16** |
| the unit `L-meta-133912` asks for, at most one NOT | 14 |

So a 16-gate monotone circuit exists that no rectangle cover of this table matches. The merged
witness shows why: it uses gates that OR a **row** literal with a **column** literal (`l 1 or r 0`,
`l 4 or r 1`, `l 3 or r 3`, ...), which is cheap on the one-hot inputs — `oneEach u v` makes
`l_a or r_b` false on exactly one of the 36 inputs — and is not a rectangle of ones at all. A cover
of ones can never produce such a gate, so the DP's 18 is not a lower bound on the monotone minimum,
and the 16 is not reachable by `witness.py`.

Two consequences for this lane:

- a unit whose budget is one or two gates under the best cover cost is **not** out of reach; it needs
  a circuit with mixed ORs, so `witness.py` alone will report "nothing within budget" while a
  circuit may exist. Of 61 offerable `Represents` units surveyed on 2026-12-04, the closest
  under-shoots are `L-meta-135846` (12 ones, budget 14, exact cover 15), `L-meta-133969` (budget
  13, cover 15) and the budget-14/cover-17 group;
- the plain one-hot CNF is not the tool for the last two gates. A pairwise operand encoding of
  `12 inputs, 36 rows` is 1496 variables and 1.1M clauses, and cadical reports `c` `UNKNOWN` on it
  after 40-45 minutes at each of 13, 14, 15 and 16 gates — including the `16` instance, which is
  satisfiable by the merged witness. Use the structure (mixed ORs, sharing) rather than brute force.

Both numbers are reproducible: `witness.py L-meta-133912 --no-compile` prints `best cover (18
gates)`, and `V_meta_124149__k16` carries the 16-gate circuit and the 16 lower bound.
