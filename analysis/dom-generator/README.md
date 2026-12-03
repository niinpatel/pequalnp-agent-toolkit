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
predecessor is absent from the table one level down**. There are exactly four admissible answers in the
framework, and the predicate is now complete: `cuthint.py` ports the two that reach into the Lean file
(`cutHitH`'s `runChoices`/`checkCutEntry` and `foundH`'s hash table), and `coversP` — which `nextD_cov` tests
before the predicate is ever consulted — is the fourth, implicit one (`coversP_ok`: a bank that does not
separate every cut pair is not `RunD`, so it needs no listing).

| why a predecessor is not listed | where it comes from |
|---|---|
| over the level's wire budget | `run_len`: a level-`s` bank has at most `s + 1` wires |
| not covered | `coversP pairs s zs`, the test `nextD_cov` prunes on: a bank of `s + 1` wires must separate *oriented* (false at `u`, true at `v`), a shorter one only has to tell the two points apart |
| `scr` | the `value6` potential: six cells, a subadditive score, and `scoreCheck` shows the bank's total score is below the goal's, so it cannot compute it (`pool6G` holds the cell codes) |
| `cutHitH` | a cut hint whose `checkCutByIdx` dispatches into `checkCutEntry dom <smaller cofactor> …` — the bank's restriction to a smaller domain is already refuted there |
| `foundH` | the bank's canonical image is a listed state at this level: `idxH` bisects the `HT` table for `hk 0 cz` and `isPerm` confirms it |

Measured on `L_meta_10652`, every state of every level (`--all`):

| namespace | cells | states | fully accounted | where it stands |
|---|---|---|---|---|
| `S_7` | 8 | 1 | **1/1** | root bank 3 wires; its 6 predecessors are 3 over budget + 3 `scr`, so the potential alone empties the level |
| `S_79` | 32 | 4 | **4/4** | `S 6 0` was the 3-unexplained case: now 2 `cutHitH` + 1 `foundH`, 0 left |
| `S_111` | 64 | 14 | 10/14 | the deepest state `S 8 0` is clean (7 `cutHitH`, 2 `foundH`); 4 states at level 7 each leave **one** predecessor live |
| `S_255` | 256 | 597 | 437/597 | deepest `S 12 0` clean (9 `cutHitH`, 1 `foundH`); 160 states at levels 8-11 leave 1-2 predecessors live |

Two exactness traps, both measured rather than reasoned about, are why `cuthint.py` transcribes the Lean rather
than paraphrases it:

- **`ori` is not optional.** `bar` evaluates both hint reasons on `cz = ori zs`, and `hk seed cz` is the key in
  the tables. `S_79`'s `S 6 0` has one predecessor that no raw-form test kills and that `foundH` kills exactly
  once `ori` is applied; the namespace's own `symsG` must be used, because `S_79` has one move set where `S_7`
  has five, and the wrong group canonicalises to a different listed state (it still "matches" one, which is how
  the mistake hides).
- **the predecessor base list is `ra.erase db`, with `ra = dws.erase da`.** Carrying the leftover bank as the
  base instead duplicates the operands, and length is what `coversP` and `run_len` test against `s + 1`. The
  duplicated banks fail the cover test, so they are reported as *dead* and hide the live banks behind them:
  fixing this took `S_111` from 14/14 to 10/14 and `S_255` from 581/597 to 437/597, i.e. both earlier numbers
  were too good.

## Where this leaves the search

Open: the 4 `S_111` and 160 `S_255` states whose predecessor is still live under the replica. One bank on
`S_111` `S 7 0` is pinned down - 7 distinct wires at level 6, `coversP` passes oriented, `scr` false, no cut
hint, `foundH` false - so the gap is a fifth mechanism or an enumeration detail not yet matched, not a decoding
error. Until it closes, a generated certificate cannot be trusted above 32 cells; it is the same class of gap
the earlier revision reported for `S_79`, now narrowed to one bank and known not to be the potential, the cut
hint, the hash hint or the cover test.


## The next milestones

1. **The refutation search** (`bar`'s data): given `(dom, goal, roots, cap, pairs)`, produce the state lists such
   that every state is refuted — successors are not covered, over budget, score-pruned (`scr`/`eval6`),
   cut-killed (`cutHitH`) or hash-found (`foundH`). The predicate it must satisfy is now complete and checkable
   from Python (`cuthint.py --all`); the search itself is not written. Validate by decoding a merged namespace
   and comparing, then by `lake env lean`.
2. **The cut growth**: `pairsG`/`pool6G` are inputs to that search and were found by an outer loop (each new
   unreachable-but-unrefuted successor contributes a pair). This is the CEGAR loop; it decides the state count,
   and the state count is the file (`analysis/frontier-engine/README.md`, "The state budget"). The loop also
   orders the cofactors, because `checkCutEntry` needs a smaller domain's `LSub` already decided.
3. **The emitter**: the packed base-16 tables plus the abbreviated-Mathlib statement
   (`tools/pnp.sh value <id> <k>`), then `localcheck.sh`. The cheap half is already known: the ~2,000-line
   verifier is byte-identical across the 2,695 merged files apart from the namespace, so it is lifted verbatim
   and only the data is generated.

Milestone 1 is the one that pays off first: at 64 cells it is the difference between 15,560 states (7.1 MB, the
plain frontier on table `14348256266` at cap 10) and the ~1,000 states a merged certificate of the same bound
holds, i.e. between over the file limit and under it.

Milestone 1's shape is settled by `automation/tools/runcert.py`, the plain engine: a top-down DFS from the root
banks in which `via` (there) becomes `dead` (here), and a successor that is dead only up to symmetry is recorded
as a hint instead of a state. `cuthint.Hints.dead` is that predicate.
