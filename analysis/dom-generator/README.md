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

## Measured: the potential is load-bearing, the enumeration is not the hard part

`nexthop.py FILE NAMESPACE [LEVEL [INDEX]]` implements the predecessor step (`next`: take a wire out of a bank,
put its operand back, with the `kept` drop variants) and asks, for one listed state, whether every predecessor is
in the table one level down. On `L_meta_10652`:

| namespace | state | predecessors enumerated | absent from the table |
|---|---|---|---|
| `S_7` | `S 3 0` (the root bank) | 6 | **6** |
| `S_79` | `S 6 0` | 10 | **8** |

All six of S_7's are the four NOT-predecessors (`0x55 = NOT 0xaa`, `0x33 = NOT 0xcc`, `0x0f = NOT 0xf0`) and
their two `kept` variants, so the enumeration is right and the table is empty at that level for another reason:
the level-2 table in `S_7` holds **0** states. The search pruned them with `scr`, the `value6` potential — the
same mechanism that makes the engine 4-16x cheaper than the plain frontier in
`analysis/frontier-engine/README.md`. So the generator's next piece is the potential, and its validation is
exact: with `scr` in place those predecessors must be pruned and the counts must match `NN`.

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
