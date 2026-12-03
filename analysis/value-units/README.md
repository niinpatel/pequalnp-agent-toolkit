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
