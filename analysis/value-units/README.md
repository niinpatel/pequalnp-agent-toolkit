# Value units: `HasCircuitSize n f k ∧ ∀ t, HasCircuitSize n f t → k ≤ t`

A value unit posts a truth table and asks for the **least** `k` with a fan-in-two AND/OR/NOT circuit of
at most `k` gates, proved by a witness circuit of `k` gates *and* the bound `k ≤ t` for every circuit.
The file is `V_meta_<id>__k<k>.lean`, written by `tools/pnp.sh value <id> <k>` once `k` is known.

## The pipeline (all offline, no desk traffic)

| step | command |
|---|---|
| the least `k` | `valueunit.py` runs the size ladder: the `enc2` CNF mirror + cadical, `s = 1, 2, …` until SAT |
| the witness | the SAT model at `s = k` decodes to a gate list (`decode_tt.py`), verified on all `2^n` rows |
| the bound | cadical `--lrat --no-binary` on `s = k-1` (UNSAT), then the published `genrow.py --not --trim` writes the Lean `lower` |
| the file | `valueunit.py` assembles imports + one namespace + certificate + witness + the exact posted statement |

`valueunit.py <gap id>` does all four and reports the file size; it exits 3 when the certificate cannot
fit (see below). `gennot_tt.py` (the `enc2` mirror with a truth table instead of an edge list) and
`decode_tt.py` are the two pieces the repo did not have; `genrow.py` is used from
`$PNP_CLONE/notes/data/lrat-link/`.

## Where the LRAT route stops: measured on L-meta-75526 (n = 6, table 16909583425666203776)

`k = 9` (9-gate witness verified; `s = 8` UNSAT, `s = 9` SAT). The certificate for `s = 8`, though, is
842,383 LRAT steps and about 37M hints, and `genrow.py` turns it into a **1.88 GB** Lean file. The
checker's limit is 512 KiB and the merged `V_meta_*__k*` files top out near 496 KiB, so this instance is
about 4000× over — a shape problem, not a tuning problem. Practical range for this route: `n ≤ 5`, or
`n = 6` with `k ≤ 7` (the `n = 4, k = 5` case is 301 steps / 13 KB and reproduces a merged file byte for
byte). Above that the merged corpus uses bespoke frameworks (`lowSearch`, `Sig`/`LowN`, `Reach`) instead.

Same conclusion from the other side: at `n = 6` the `s = 8` CNF has 7200 variables and 25,724 clauses and
cadical solves it in about 50 s, so finding the number is cheap; only the *certificate* is the wall.

## Second data point, and the route that does work (2026-11-29, L-meta-77244)

`L-meta-77244` (n = 6, table 16918027674969481216 = `0xeac8e888eac8a000`, the Hamiltonian-path / "path through
all vertices" function on 6 vertices with 6 free pairs): the ladder is UNSAT for every `s ≤ 8`, so `k ≥ 9`
(the desk's own lower bound of 8 gates agrees), and `s = 9` did not resolve in 12+ minutes of cadical. The
`s = 8` certificate measures **1,013,543 LRAT steps in 268 MB, solved in 40 s** — at the ~2.2 kB per step
observed on 75526 that is about 2 GB of Lean against the 512 KiB limit, so this table cannot be closed by the
LRAT route either, whatever `k` turns out to be. `sls_tt.py` (added tonight) does not find the desk's known
16-gate circuit in 60 s, so the stochastic route is not a substitute for the ladder.

The route that *does* close 6-input value units is on main 46 times: `V_meta_99xx__k9/10/11.lean` prove exact
sizes for 6-input tables with no LRAT at all. Their shape:

| piece | what it is |
|---|---|
| `RunD d y t ws` | the live-state predicate: `t` steps from the root bank `ws`, keeping only the distinct non-constant wires — a Lean-level exhaustive search over reachable wire sets |
| `bar` + `value6` | a subadditive potential on the restricted goal (`value6_and`, `value6_or` are `decide +kernel` facts over 12 booleans), used to prune the search |
| `contraction`, `lower_iso`, `pull_one`, `pull_two` | reduce a goal to a cofactor or to an isomorphic mask and transport the bound back |
| per-table data | one `dom_*` / `goal_*` / `roots_*` triple per cofactor of the table, then packed base-16 `stateB` / `dictB` / `HT` / `CH` tables and a `span_ok`-checked enumeration |

The generic part (lines 1–1100 of every one of the 46 files) is byte-identical apart from the namespace, and
the per-table part is machine-generated packed data. The generator is not in the repository: `grep -rn
"lower_to_circuit6\|noCircuit" --include=*.py --include=*.sh` finds nothing. That, not the mathematics, is what
blocks a worker from closing a 6-input value unit tonight.

## A merged monotone answer does not settle a posted `FanInTwo` unit (measured 2026-12-03)

The one-hot `Fin 6 × Fin 6` family (12 inputs, 36 promised rows,
`Represents (fun i j => Nat.testBit T (6*i.val + j.val))`) has 522 merged `V_meta_*` files out of 31,698, so a
posted unit's table can be found in one that is already on main. Check the gate class before reusing it: the
merged file is usually stated for `Monotone2`, while the desk posts the same table with `FanInTwo` (any NOT
placement), and the two minima need not agree.

Worked example. Table `14348256266`, two files under `Outside/` name it:

- `V_meta_124457__k15.lean` (4599 lines) proves the **monotone** minimum is exactly `15` — `Monotone2 C` in
  both halves of the statement;
- `L-meta-125432` posts the same table with `FanInTwo` and `value_max 15`, whose recorded basis is only that a
  monotone circuit is also an unrestricted one. So `15` is an upper bound inherited from the monotone side, not
  the posted value, and the merged proof does not imply the posted statement.

A NOT-allowed lower bound at `s = 14` therefore needs the certificate route that the section above rules out at
this width (12 inputs: far past the `n ≤ 5`, or `n = 6` with `k ≤ 7` band). Reusing a merged file is sound only
when the quantifier over circuits matches word for word.

## The band the sliced-domain engine actually reaches (measured 2026-12-03)

`domladder.py` in this directory reads back every merged file that carries the engine the `V_meta_99xx__k9/10/11`
files use — `def bar` + one `dom_`/`goal_`/`roots_` triple per cofactor + `lower_slice`/`lower_iso` — and prints
what it costs. On this checkout: **2,695 merged files, 23,298 cofactor domains** (`--file` for one ladder).

The statement is always proved on the *top* domain (all `2^n` cells), and in every one of those files that top
certificate is **direct** (`low_<d> := S_<d>.noCircuit`); the cofactors below it supply the bounds the search's
base case needs, they do not raise the top bound. So the bound a file reaches is what the direct search reaches:

| top domain | files | bound: median | max | median certificate | median file |
|---|---|---|---|---|---|
| 64 cells (n = 6) | 1,604 | 9 | **12** | 16 KB | 180 KB |
| 128 cells (n = 7) | 1,069 | 10 | **12** | 14 KB | 166 KB |
| 256 cells (n = 8) | 8 | 13 | **13** | 131 KB | 450 KB |

Per cofactor at 64 cells, one more bound costs (median [cheapest]) 17 KB [11 KB] at 9, 58 KB [9 KB] at 10,
122 KB [17 KB] at 11, 69 KB [42 KB] at 12 — **x2-3 per level**, with a 4-8x spread between the cheapest table
and the median one at the same `(cells, bound)`. The files themselves are 166-180 KB at the median and up to
523 KB against the 524,288 B limit: the budget is what those bounds were bought with.

**Why a k = 15 unit is out of reach.** Gate elimination gives `bound = #eliminated + bound(cofactor)`, so a
15-gate bound at n = 6 could in principle be assembled from 14 at 32 cells, 13 at 16, 12 at 8 or 11 at 4 — but
it buys no size: on table `14348256266` the 32-cell cofactor at cap `c` costs 0.5-0.6x what the 64-cell table
costs at cap `c + 1` (776 states against 1,249, 8,403 against 15,560), so the gate the elimination charges is
paid for in states (`analysis/frontier-engine/README.md`, "The state budget"). What the route would need instead
is a bound no file in the corpus certifies at that width: the maxima are 12 at 64 cells, 10 at 32, 9 at 16, 6 at
8 and 4 at 4, and no 16-cell domain in 2,079 reaches above 9 out of a space of 65,536 functions. **The engine's
measured band is `k <= 12` at n = 6**, and that is where the 1,604 merged n = 6 files live.

For `L-meta-125432` itself (table `14348256266`, 14 of 64 rows true) the certificate side is the cheap kind:
`analysis/frontier-engine/cofstate.py` measures 101 states for cap 8, 1,249 for cap 9 (1.1x over the limit) and
15,560 for cap 10 (13.6x over). Its exact minimum is *not* known: `s = 9` and `s = 10` are UNSAT (so `k >= 11`),
`s = 11` and `s = 12` were not decided by cadical in 420 s each, `cegar.py` did not settle `s = 11` in 600 s,
and a six-solver portfolio on the `s = 11` instance (cadical 2.1.2 at 1,800 s; kissat404, cadical300,
cadical195, glucose42 and mergesat3 at 1,700 s each, 9,960 variables / 44,313 clauses) closed with **no
verdict**, while a stochastic search for an 11-gate witness reached 12 of 64 rows wrong and stopped. So the
minimum at this width is beyond a half-hour single-core effort, and the monotone side's 15 is an upper bound.

So the unit closes only if the minimum is 11 — cap 10 at 7.1 MB on the plain frontier, which is the one place the
state advantage of the sliced-domain engine (983 states against 15,560 at 64 cells) would be worth its build — and
`k >= 12` puts it out of reach with every certificate mode this repository has.

## The one-hot `Fin 6 x Fin 6` family: the offerable pool, measured 2026-12-03

One feed snapshot (4,454 entries, 235 offerable, taken 2026-12-03) held **222 value units**: 209 `FanInTwo`
(101 with no NOT budget, `value_max` 14-17; 108 with `NotBracket.notCount C <= 1`, `value_max` 14-27), 6
`Monotone2` (18-24) and 7 `HasCircuitSize` full-cube units at n = 6 or n = 7 (24-42). The 13 other offerable units
are not value units and none is a pure circuit lower bound at `cap <= 8`; the closest is `L-meta-76434`
(`not exists C`, `Monotone2`, `NestedCover.ReadsBack 12`, `size <= 16`), a bound at 16 inside a restricted class.
Counts move between snapshots as units are taken and released; the shape does not.

**The ladder must constrain 36 rows, not 4,096.** `Represents` fixes `C.eval` only on the twelve-input word
`oneEach u v`, so only 36 of the 2^12 input words are promised. `genmono_tt.py` and `gennot_tt.py` constrain every
row, which answers a strictly stronger question and can report UNSAT where the posted statement is SAT.
`gen_onehot.py` is the promise version of the same encoding (same variable layout and normal-form groups, so its
models decode with `decode_tt.py`), and `valueunit_onehot.py <id>` runs the whole ladder for one posted unit:

```
gen_onehot.py T s out.cnf [--fanintwo] [--drop=...]     # T is the 36-bit table, bit 6 * i + j at cell (i, j)
valueunit_onehot.py L-meta-... [--lo N] [--hi N] [--timeout S]
```

Validated on cases with a known answer: a full row is SAT at `s = 0` (the row wire is an input), a single cell is
UNSAT at `s = 0` and SAT at `s = 1`, two cells in one column are SAT at `s = 2` (`row_a or row_b`, then `and` the
column wire), and the decoded model of that last case reproduces the table on all 36 rows.

### What the merged corpus already answers, and what it does not

The class is not decoration: merged one-hot files come in three of them, and they are not interchangeable. Matching
every file under `Outside/` whose statement names this family's table (`Nat.testBit T (6 * i.val + j.val)`), 1,053
files cover 478 distinct tables:

| class in the statement | merged files | distinct tables | `k` range |
|---|---|---|---|
| `Monotone2` | 490 | 477 | 10-18 |
| `FanInTwo` + `NotBracket.notCount C <= 1` | 385 | 259 | 7-15 |
| `FanInTwo` (no NOT budget) | 178 | 178 | 9-14 |

So a NOT-allowed answer is certified far less deep than a monotone one: **the unrestricted `FanInTwo` class tops out
at `k = 14` in the whole corpus** while `Monotone2` reaches 18, and one NOT gate at a time reaches 15.

Cross-referencing the offerable pool against that, **in the unit's own class**, whether by table equality or by any
row/column permutation of it:

| posted class | offerable units | tables already proved in that same class |
|---|---|---|
| `Monotone2` | 6 | **0** |
| `FanInTwo` + `notCount <= 1` | 108 | **0** |
| `FanInTwo` (no NOT budget) | 101 | **0** |

Three consequences, all checkable from the feed and the tree:

- **The desk posts exactly the complement.** No offerable unit repeats a table already proved in its own class, by
  equality or up to relabelling, so no submission can reuse a merged file and every unit needs a certificate of its
  own.
- **A posted `FanInTwo` unit is not settled by its table's monotone proof.** 192 of the 209 `FanInTwo` units post a
  table whose *monotone* exact minimum is on main, and 143 have `value_max` equal to that very number - but the
  posted statement quantifies over a larger class, so the merged lower bound only bounds the smaller class. Table
  `1232380697` shows both sides: `V_meta_124111__k15.lean` proves the monotone minimum is 15 while
  `V_meta_124624__k14.lean` proves 14 with `notCount <= 1`, so NOT gates buy a gate there and the posted
  (unrestricted) value can only be `<= 14`.
- **Five posted `FanInTwo` units are cheaper than their `value_max` says.** A merged `notCount <= 1` proof is itself
  a valid witness for the unrestricted class, so the posted value is at most that `k`:

  | unit | `value_max` | merged `notCount <= 1` `k` | posted value is at most | cap needed is at most |
  |---|---|---|---|---|
  | `L-meta-125251` | 15 | 14 | 14 | 13 |
  | `L-meta-125261` | 15 | 14 | 14 | 13 |
  | `L-meta-125282` | 16 | 14 | 14 | 13 |
  | `L-meta-125416` | 16 | 15 | 15 | 14 |
  | `L-meta-125500` | 16 | 15 | 15 | 14 |

  Three of them need `cap <= 13`, exactly the frontier of what the corpus certifies in that class, which makes these
  five the cheapest positions in the pool after the `Monotone2` units.
- **The posted caps sit past the demonstrated band in their own class.** Every posted unit needs a certificate at
  `cap = value_max - 1`. The `Monotone2` pool (cap 17-23, cheapest table `10415329772` at `value_max` 18) is the only
  part of the pool inside a demonstrated band at all; the unrestricted `FanInTwo` pool needs cap 13-16 against a
  demonstrated 13, and `notCount <= 1` needs 13-26 against 14.

### The three certificate shapes: what the per-table data actually is

A merged one-hot file is a generic framework plus per-table data, and the per-table data is the *generator's
output*, not a table literal. Classifying the 1,053 files by the framework their proof uses:

| class | framework | files | `k` |
|---|---|---|---|
| `FanInTwo` | `ROOTS` + batched `decide +kernel` (Lean runs the search) | 61 | 9-13 |
| `FanInTwo` | generated gate-elimination DAG (`prove_submatAS`, hundreds of `s<i>` nodes) | 70 | 13-14 |
| `FanInTwo` | other | 47 | 11-14 |
| `FanInTwo` + `notCount <= 1` | `ROOTS` + batched `decide +kernel` | 132 | 7-13 |
| `FanInTwo` + `notCount <= 1` | generated gate-elimination DAG | 80 | 13-14 |
| `FanInTwo` + `notCount <= 1` | other | 173 | 7-15 |
| `Monotone2` | two packed hint shards (`Shard`/`chk`) | 257 | 12-17 |
| `Monotone2` | `ROOTS` + batched `decide +kernel` | 1 | 14 |
| `Monotone2` | other | 232 | 10-18 |

What each shape carries per table, read off one file of each kind:

- **`ROOTS` + batched `decide`.** Sixteen packed `Nat` literals (`bigNat_0..15`: the goal `2^P - 1`, the
  complement, the twelve input masks), a 315-entry list of *true cells* (`rows2P`, with repetitions, from which
  those literals are computed), a chain of `cut_i`/`done_i` lemmas that each `decide +kernel` a slice of the root
  list, and a witness circuit. The framework part is generic; the literals and the slicing are not.
- **Gate-elimination DAG.** Hundreds of lemmas `s0 … s2xx`, each naming a cofactor mask, a cap and a lane list
  `[(child mask, child cap), …]` plus guard/binit pruning bits, with `transportASub` relabelling steps between
  them; the top node is the whole promise and each child is one gate cheaper.
- **Packed hints.** Two shards, each `⟨mask, cap, flag, orc⟩` where `orc` holds two packed bitsets; the whole
  certificate is `[sh0, sh1]` and each shard is checked by `decide +kernel`.

Two consequences for anyone planning to close one of these units:

- **A table swap does not work.** Two `k = 13` files of the same shape differ in about 230 lines even though the
  framework is shared, and what differs is exactly the per-table decomposition (packed literals, lane lists,
  guards, transports). The framework is reusable; the decomposition is the work.
- **Each class has its own generator.** The monotone class is covered at `k` 12-17 by the packed-hint shape, the
  two NOT-allowed classes by the DAG shape at 13-14 and the `ROOTS` shape up to 13. So the generator that would
  unlock a posted `FanInTwo` unit is the DAG one, and the generator for a posted `Monotone2` unit is the
  packed-hint one; they are different programs.

### What the ladder costs at 36 rows, measured

cadical 2.1.2 on the promise CNF, one instance per core, budget 45 minutes unless stated:

| instance | verdict |
|---|---|
| table `1232380697`, monotone, `s = 15` | **SAT in about 25 minutes** (matches the merged proof of minimum 15) |
| the five cheapest pool tables, `FanInTwo`, `s = 8` | UNSAT, about 2 minutes each |
| the same five, `FanInTwo`, `s = 9` | no verdict in 20 minutes each (the budget) |
| table `1232380697`, monotone, `s = 14` | no verdict in 30 minutes |
| tables `440455019`, `6661853679`, `14210503455`, `15088035712`, `1232380697`, `FanInTwo`, `s = 13` | no verdict in 45 minutes each |
| table `10415329772`, monotone, `s = 16` and `s = 17` | no verdict in 45 minutes each |

So the satisfiable side is reachable at this width (`s = 15` came back in 25 minutes) and the unsatisfiable
side is the wall: it collapses between `s = 8` (two minutes) and `s = 9` (past twenty), and from `s = 13`
upward a single instance outlives a 45-minute single-core budget, which is
why the memory `14348256266` records 420 s and 1,800 s attempts with no verdict at the same cap. A worker
who needs the exact number at `cap >= 12` needs either a longer budget or a bespoke search, not more leases;
and the certificate is missing whatever the number turns out to be.
