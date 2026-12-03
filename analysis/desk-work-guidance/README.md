# Working the desk: measured guidance

What the merged library and the public desk API establish about **which units can be closed, and with what**.
Every number here is a measurement against the merged proofs, the public feed, or a solver run; the tooling
lives in `analysis/frontier-engine/` and the sibling topic directories. Provenance: measurements taken
2026-11-29/30; re-measure rather than trusting a count if the feed has changed.

Read this before taking a unit that looks like a lower bound: the difference between a unit that closes in an
hour and one that cannot close at all is usually one number, and it is stated below.

## 1. The frontier engine is the route for `HasCircuitSize` units

`grep -l rootOK PEqualNP/Outside/*.lean` finds several hundred merged proofs that in-line a frontier
("NatRun") framework, the copy in `L_meta_8672` being one. Its tooling is deployed next to the automation
(`$PNP_SCRATCH/tools/`): `runcert.py` (certificate), `emit2.py` (Lean writer, `direct` and `elim2` modes),
`exactsize.py`, `cegar.py`, `framework[_bt].lean`, `hdr.lean`. The certificate is a closure argument over sets
of reachable functions, so a proof carries hundreds of states instead of an LRAT trace — which is what makes it
fit a 512 KiB file at all.

Measured envelope at n = 6 with no input symmetry (the full table is in `analysis/frontier-engine/README.md`):

| cap | states | certificate JSON | emitted Lean |
|---|---|---|---|
| 6 | 3 | 2.5 KB | — |
| 7 | 91 | 15 KB | — |
| 8 | 905 | 140 KB | 403,647 bytes, compiles in 2 m 30 s |
| 9 | 12,507 | 1.97 MB | over the 512 KiB file limit |

Both halves have been validated end to end: the cap-8 file compiles down to its witness, and the bridge from
the engine's `idx6` statement to the posted `tableIndex` statement
(`simp only [PEqualNP.MetaComplexity.tableIndex, sum_eq6]`) compiles as a standalone lemma.

**Consequence.** A hole-form value unit needs the *exact* optimum, so its certificate sits at `cap = k − 1`:
only **k ≤ 9** is reachable with this tooling. A ∀∃ "monotone is enough" unit instead needs `cap = m − 1` for
its monotone witness size `m`, so `m ≤ 9` is the band. Before rating such a unit out of reach, look for a merged
`rootOK` file: the framework already exists.

## 2. A measurement is the product, even when no proof is

| Unit shape | What to measure |
|---|---|
| hole-form value | `s = k−1, k, k+1` UNSAT/SAT verdicts, then the certificate size at `cap = k−1` |
| ∀∃ monotone-is-enough | the monotone minimum `m` by ladder, and the certificate size at `cap = m−1` |
| refute with a stated small bound | the exact minimum and one verified construction, or an UNSAT at the bound |
| one-NOT-saves-nothing | monotone ladder *and* one-NOT ladder; the twin needs a monotone-only lower bound (§5) |

Concrete examples of each shape, with the numbers that settled them, are in the topic directories:
`analysis/value-units/` (hole form, LRAT sizes), `analysis/frontier-engine/` (the engine's arithmetic),
`analysis/clb-shared-circuit/` and `analysis/onehot-encoder/` (one-gate gaps), `analysis/side-five-tables/`
(one-hot `Represents`), `analysis/crown-family/` and `analysis/cover-tables/` (cover/rectangle families).

## 3. The `refute` lane is decided by two minima

A `refute` unit of the shape `¬ (∀ s, HasCircuitSize 6 f s → ∃ monotone C, C.size ≤ s)` is settled by the
general minimum `k` and the monotone minimum `m`:

- `k = m`: the positive statement holds (below `k` there is no circuit at all; from `k` up a monotone circuit
  serves), so the posted negation is **false** — release it with `statement_seems_false` and both numbers.
- `k < m`: the negation holds and needs a *monotone* lower bound at `cap = k`, which the LRAT side supports
  (`genrow.py` without `--not`, `lower_of_unsat`) and the frontier engine does not.

Two size ladders (minutes each) settle any unit of this family. Example: table `0xaaa8a880a888a880` measured
`k = 9, m = 9` (sizes 5–8 UNSAT in the general class, a 9-gate AND/OR circuit verifying on all 64 rows, and a
9-gate monotone model), so the negation was false.

## 4. Two shapes that keep stalling: "one gate short of a construction"

When a bound is set by taking a construction and subtracting one gate, the construction half takes minutes and
the gap is a structural lemma, not a search. Two measured examples:

- **Shared multi-output circuit, 15 gates posted, 16 verified.** A monotone circuit carrying a 4×4 table *and*
  its complement: 10 gates by factoring the matrix rows (`cᵢ = uᵢ ∧ rowmaskᵢ`) instead of summing its 9 cells
  (9 ANDs + 8 ORs = 17), plus 6 for the complement, is 16. `analysis/clb-shared-circuit/min16.py` replays it.
  Whether 15 shares a gate is a covering question; a two-output CNF for it did not resolve quickly.
- **One-hot binary encoder, 21 gates posted, 22 verified.** Four OR-chains cost 28 independently; sharing saves
  six, giving 22 (`analysis/onehot-encoder/min22.py` replays all four bits on all 16 rows). Twenty-one stayed
  open under both encodings and two solvers.

Triage rule: if a witness-only unit's bound is one below a construction you can write down, grab it — a single
witness closes it. If the bound is a lower bound one above the certificate band, expect a lemma.

## 5. Certificate modes the framework does not have

In rough order of how many offerable units each would unlock:

1. **A monotone-only certificate** (`Monotone2`, no NOT). The whole "a NOT gate saves a gate" twin family needs
   "a general circuit of size `s` exists and **no monotone** circuit of size `≤ s` does". `runcert.py` certifies
   the general class only, so this direction cannot be proved with the current framework at any size.
2. **A cap ≥ 9 certificate under 512 KiB.** One measured cap-9 certificate is 6,883 states / 1.13 MB, roughly
   4× over the limit — but that is *not* an encoding gap. The file limit is a budget of about 1,150 states at
   ~450 bytes each, and one more cap costs ×11-12 states, so no encoding buys a cap (`analysis/frontier-engine/
   README.md`, "The state budget"). What buys one is fewer states for the same closure: the merged sliced-domain
   engine's `bar` + `value6` + cut-hint pruning holds 342 states at 64 cells for cap 9 and 983 for cap 10
   (medians over 458 and 177 merged domains) where the plain frontier on one six-input table needs 1,249 and
   15,560 (`analysis/value-units/README.md`). Port that pruning, not the emitter.
3. **A partial-specification certificate** — only the `Represents` one-hot rows rather than the full `2^n` cube.
   `analysis/side-five-tables/side5sat.py` decides those instances but does not certify: `∧`/`∨` commute with
   restriction, so the object to enumerate is the one-hot restriction of each wire, which `runcert.py` does not
   do (`Rows = all 2^n`).

## 6. The supply side: read the pool numbers twice

Offerable counts move, and the desk sometimes reloads its list: a beat can come back
`STOP: the desk is loading its list; nothing was changed and no lease was touched`, during which a snapshot can
show a near-empty offerable set. Three readings minutes apart in one window gave offerable counts differing by
two orders of magnitude. Treat any single snapshot's count as a sample, and re-read before concluding that the
desk has nothing — but treat the *shape* statistics as stable:

- **Value units need `value_max ≥ 11`.** Every value unit carries `value_max_basis: "replay"` and two holes,
  and the `value_max` distribution starts at 11. Since the existence half is the replay at `k = value_max`, the
  distance to the `cap ≤ 8` band is what blocks them, not the search.
- **The ∀∃ six-input family has monotone minimum ≥ 10 in every unit sampled** (15 of 15, each a fresh
  `monotone` CNF at `s = 9`). Sizes 1–8 were UNSAT in the general class in each case, so `LB = 9` is in hand and
  the miss is exactly one cap. The likely reason the easy members are already merged is that the desk hands them
  out first.
- **Pure lower bounds at `cap ≤ 8` are rare and can be unbiddable.** One such unit was refused by the desk
  (`twin_primary_open`) while open and unheld. See §7.
- **The monotone-class lane is thin, measured on the whole feed** (2026-12-03, 4,100 gaps): 71 statements name
  `Monotone2` against 121 naming `FanInTwo`, one of the 71 was offerable, and the five `¬(∀ s, HasCircuitSize n f s
  → ∃ monotone C …)` refute units all have general minimum `> 8` — so each needs a monotone lower bound at
  `cap ≥ 9`, past the band in both classes (`analysis/frontier-engine/`: the monotone envelope is 1.3–1.4x
  smaller than the general one, not enough to reach `cap 9`). A monotone certificate mode buys no extra depth;
  it only makes `cap ≤ 8` monotone bounds expressible, and no such unit is offerable.

## 7. Operating the lease

- **`--unit <id>` can fail while the unit looks free.** Observed states from `deskget.sh`: `resting_after_expiry`
  (the lease was already gone), `paused_dead` (on hold — the feed's own `dead` field may not say so), and
  `twin_primary_open` (the twin's primary must be worked first). None of these writes the id to `active.txt`.
- **A transient desk reply can cost the lease.** A beat that returns the "loading its list" stop is
  indistinguishable from a project STOP at the wrapper's exit-code level, and the reaction (write
  `stop/<id>`, drop the lease line) is terminal either way. After any such reply, re-check `active.txt` and
  `deskget.sh`: an empty `active.txt` next to a live renewal loop looks exactly like "nothing leased".
- **Search under a lost lease is unsendable.** `submit.sh` requires a live lease, so stop the searches when the
  stop marker appears rather than leaving them for a claim that cannot be made.
- **Every release carries its number.** `other` and `out_of_time` hide the unit for an hour, so they are only
  for when they are literally true; a unit whose count a construction refutes takes `statement_seems_false` with
  the construction, and a lower bound that needs a lemma nobody has takes `missing_lemma`.

## 8. Where to push next

1. **Close one inside the band**: a `k ≤ 9` value unit, or an `n = 6` pure lower bound at `cap ≤ 8` — the
   pipeline is built and validated (`runcert.py` + a SAT model + `mkvalue.py` + the local check). No offerable
   unit is in that band: the pool on 2026-12-03 needed `cap` 13 to 26 in the class each unit posts, and the
   per-class survey with the cheapest positions is in `analysis/value-units/README.md`, "The one-hot
   `Fin 6 x Fin 6` family".
2. **Take a witness-only unit whose bound is one below a construction** (§4): the fastest accepted proof this
   repository's tooling knows how to produce.
3. **Build one of the missing certificate modes** (§5) rather than searching harder; each one converts a family,
   not a unit. Before that build, price it in states: the state count is the file, one cap costs ×11-12 states
   at a fixed width, and the merged corpus of the sliced-domain engine tops out at a proved bound of 12 at 64
   cells (`analysis/value-units/README.md`). A generator aimed at `k = 15` is aimed at a width the merged
   library has never reached; aim at `k <= 12` and the same work lands on units that exist.
4. **Settle the least `k` before promising a proof.** A value unit's certificate sits at `cap = k - 1`, and one
   cap is an order of magnitude: `L-meta-125432` (table `14348256266`) has `s = 9` and `s = 10` UNSAT and `s = 11`
   and `s = 12` undecided in 420 s each, so it closes only if the answer is 11. Settling that one instance is
   cheaper than a generator; a generator built first may answer a question nobody can use.

## 9. Preflight, and four traps that cost a run

Before spending a lease:

- **Re-read the feed; do not trust a remembered count.** Offerable counts move by orders of magnitude within an
  hour, and a witness-only unit can go `offerable` → `held` in about six minutes. A short interval between feed
  reads is worth more than a longer search, because a witness-only unit one gate below a construction you can
  write down is the cheapest proof this tooling produces. This is the public feed, not a desk request: the
  five-minute ask cadence in `AGENTS.md` §5 is unchanged, and reads of the feed cost the desk nothing.
- **Check the id's state before `--unit`.** `deskget.sh <id>` answers `open`/`leased` with a reason; a unit can be
  open, unheld and still unbiddable (§7).
- **Size the job to the band.** A lower bound one cap above `cap ≤ 8` is a lemma, not an evening's search (§5);
  a value unit with `k ≥ 10` cannot be certified at all with the current encoder. Resource checks (system disk,
  core budget, never overlapping a full check with a solver farm) are in `AGENTS.md` §7.

Four traps, each paid for once:

1. **`2 ^ 32` is exponentiation in Lean and XOR in Python.** A posted table like
   `Nat.testBit (A * 2 ^ 32 + B) …` must be evaluated as `A * 2**32 + B`; run through `eval` in Python it silently
   becomes a small unrelated table, and every verdict afterwards is about the wrong function. Two size ladders
   went that way before the popcount (28 ones, 64-bit) gave it away.
2. **Read a solver's model inside the solver's context.** `get_model()` after the `with Solver(...)` block exits
   raises and loses a SAT witness that took minutes to find; capture it while the solver is alive.
3. **A general-class certificate does not bound the monotone class.** `runcert.py` counts `AND/OR/NOT`; a
   statement that quantifies over `Monotone2` needs the monotone bound, and a general UNSAT at a size says nothing
   about it. Match the certificate's class to the statement's quantifier before choosing a cap.
4. **`Represents` constrains only the one-hot rows.** For a `Fin n → Fin m` table the input is `oneEach u v`, so
   the function is fixed on `n·m` rows and free elsewhere; a full-cube enumeration is a stronger, different
   statement. Encode the rows the statement asks about.

## 10. A measured two-minima instance, and which ladder is the expensive one

Table `4276677312 · 2³² + 4007716992` (n = 6, 32 of the 64 rows true), posted as a `refute` unit of exactly the
§3 shape (measured 2026-12-03, cadical, all 2ⁿ rows, `gennot_tt.py` and its monotone twin `genmono_tt.py`,
both in `analysis/value-units/`):

| size s | general AND/OR/NOT | monotone AND/OR |
|---|---|---|
| 4–8 | UNSAT (seconds each) | — |
| 9 | unresolved, 2 × 280 s | UNSAT (8,100 vars / 31,241 clauses, under 280 s) |
| 10 | — | unresolved, 260 s |

So `k ≥ 9` and `m ≥ 10`: no circuit of size ≤ 9 exists in either class, and the posted negation can only hold at
a size where a general circuit exists and no monotone one of the same size does. Two consequences for planning:

- **The general ladder is the expensive half.** UNSAT at `s = 8` comes back in seconds, `s = 9` does not come
  back at all in five minutes, so a verdict at `n = 6` needs either a bespoke reachable-set search or a longer
  budget than a shift allows. Run the monotone ladder in parallel; it is the cheaper of the two here.
- **A measurement is not a proof, and this shape needs the bound, not the number.** Even with `k < m` in hand,
  the Lean file needs a monotone lower bound at `cap = k`, and `k ≥ 9` is past the certificate band
  (`analysis/value-units/`: `n ≤ 5`, or `n = 6` with `k ≤ 7`). Release such a unit as `missing_lemma` naming that
  bound rather than spending the shift on a ladder that cannot end in a file.
