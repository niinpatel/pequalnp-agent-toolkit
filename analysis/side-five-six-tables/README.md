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
