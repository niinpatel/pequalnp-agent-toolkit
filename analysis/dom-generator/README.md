# The closing framework's generator: what is missing, and the first piece of it

`analysis/value-units/README.md` ("The band the sliced-domain engine actually reaches") shows the merged
sliced-domain engine certifies `k <= 12` at n = 6, and that its *bound* comes from a direct search on the top
domain. Building that search is what issue 10 calls option (1). This directory is that build, one verifiable
piece at a time.

## What a merged file already is, and what it is not

A merged `L_meta_*` file of this family carries two halves: a **verifier** (about 2,000 lines, byte-identical
across the 2,695 files apart from the namespace) and **packed data** (`dom_`/`goal_`/`roots_` per cofactor, then
`pairsG`, `pool6G`, `symsG`, `NN`/`HT`/`dictB`/`stateB`/`CH`/`CN`/`CV`). The verifier is on main; the generator
that produced the data is not. So the generator cannot be read off the corpus — it has to be rebuilt, and the
*acceptance test* is the corpus: the data must satisfy the predicates the verifier checks.

Per namespace `S_<d>`, those predicates are exactly three:

| obligation in the file | what it says | how `decode.py` checks it in Python |
|---|---|---|
| `checked s i`, `s <= cap`, `i < NN s` | `bar` refutes every listed state: its successors are either listed, score-pruned, cut-killed, or found by hash hint | decodes the state list and checks the states are distinct and inside `dom` |
| `rootChecked` (`span RootG 3 \|roots\|-1`) | the root bank itself is refuted at the levels a run can have | the bank separates every cut pair (`unorientedCov`) |
| `proper_failG` | no *proper* sublist of the root bank separates every pair | all `2^|roots| - 1` proper sublists fail the cut test |

The cut pairs are `(u, v)` with `dom(u) = dom(v) = true`, `T(u) = false`, `T(v) = true`: any wire set that
computes the goal must contain one wire that tells `u` from `v`.

## The packing, as validated here

Per namespace (`def S`, `def stateWires`, `def wireSAt` in the file):

```
stateB s (j/256) (j/16 % 16)   holds 16 slots of `stateW s` bits; slot j % 16 is the state
slot                           = 4-bit wire count, then the wire ids at `idW` bits each
wireAt i                       = fld (dictB (i/128) (i/8 % 16)) 256 (i % 8)     -- 8 wires per word
stateWires n ids               = wireAt (ids &&& (2^idW - 1)) :: stateWires n (ids >>> idW)
```

`idW` and the wire cap are **per namespace** (they are the only thing that changes between files): measured here,
S_7 is 2-bit/cap 3, S_79 3-bit/cap 8, S_111 4-bit/cap 15, S_255 8-bit/cap 138.

## Verified so far (2026-12-03)

`decode.py FILE NAMESPACE [--states]` unpacks a namespace and re-checks the table above. On `L_meta_10652`:

| namespace | cells | roots | pairs | states per level | checks |
|---|---|---|---|---|---|
| `S_7` | 8 | 3 | 6 | 3:1 | pairs are cuts; 7 proper sublists cut-covered = false; `S 3 0` is the root bank itself |
| `S_79` | 32 | 5 | 25 | 5:3, 6:1 | as above with 31 proper sublists; matches `NN` |
| `S_111` | 64 | 6 | 46 | 5:1, 6:6, 7:6, 8:1 | as above with 63 |
| `S_255` | 256 | 8 | 152 | 7:13 … 12:1 (597) | as above with 255 |

`S 3 0 = {0xaa, 0xcc, 0xf0}` is the root bank recovered from packed data alone, and 255 proper sublists failing
the cut test is `proper_failG` — both are `decide +kernel` facts in the Lean file, reproduced independently.

## The refutation predicate, measured piece by piece

`nexthop.py FILE NAMESPACE [LEVEL [INDEX]]` implements the predecessor step (`next`: take a wire out of a bank,
put back what computed it, with the `kept` drop variants) and then asks, for one listed state, **why each
predecessor is absent from the table one level down**. There are exactly three admissible answers in the
framework, and the tool now classifies all three:

| why a predecessor is not listed | where it comes from |
|---|---|
| over the level's wire budget | `run_len`: a level-`s` bank has at most `s + 1` wires |
| `scr` | the `value6` potential: six cells, a subadditive score, and `scoreCheck` shows the bank's total score is below the goal's, so it cannot compute it (`pool6G` holds the cell codes) |
| `cutHitH` | a cut hint whose `checkCutByIdx` dispatches into `checkCutEntry dom <smaller cofactor> …` — the bank's restriction to a smaller domain is already refuted there |

Measured on `L_meta_10652`:

| namespace | state | predecessors | listed | over budget | `scr` | cut hint | **unexplained** |
|---|---|---|---|---|---|---|---|
| `S_7` (8 cells, a leaf) | `S 3 0` | 6 | 0 | 3 | 3 | — | **0** |
| `S_79` (32 cells) | `S 6 0` | 10 | 2 | 0 | 5 | — | 3 † |

`S_7` is fully accounted for: its single 48-bit pool code is enough to empty the level-2 table, which is the
potential doing exactly the work the plain frontier does with an order of magnitude more states.

† The three left over in `S_79` are **identified but not yet re-implemented**: `CN 4 = 1` and `CN 5 = 4` mean the
namespace installs cut hints, and its `checkCutByIdx` dispatches `hint &&& 255` into
`checkCutEntry dom_7 roots_7 4` and `checkCutEntry dom_15 roots_15 5` — a bank is dead when its restriction to a
smaller cofactor is already proved there. `checkCutEntry` itself calls `runChoices dSub rootsSub p k`, a pool
builder inside the framework, so porting the hint is one more piece before those three can be confirmed rather
than attributed.

## The next milestones

1. **The refutation search** (`bar`'s data): given `(dom, goal, roots, cap, pairs)`, produce the state lists such
   that every state is refuted — successors are listed, score-pruned (`scr`/`eval6`), cut-killed (`cutHitH`) or
   hash-found (`foundH`). Validate by decoding a merged namespace and comparing, then by `lake env lean`.
2. **The cut growth**: `pairsG`/`pool6G` are inputs to that search and were found by an outer loop (each new
   unreachable-but-unrefuted successor contributes a pair). This is the CEGAR loop; it decides the state count,
   and the state count is the file (`analysis/frontier-engine/README.md`, "The state budget").
3. **The emitter**: the packed base-16 tables plus the abbreviated-Mathlib statement
   (`tools/pnp.sh value <id> <k>`), then `localcheck.sh`.

Milestone 1 is the one that pays off first: at 64 cells it is the difference between 15,560 states (7.1 MB, the
plain frontier on table `14348256266` at cap 10) and the ~1,000 states a merged certificate of the same bound
holds, i.e. between over the file limit and under it.
