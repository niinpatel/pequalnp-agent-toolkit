# Shared multi-output monotone circuits: the `L-clb-212` shape

`L-clb-212` (weight 80, lane main, depth 0) asks for a proof that **no** monotone AND/OR circuit of at most
15 gates carries both a 4×4 table and its complement as wires:

```
¬ ∃ C, Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧
      ∃ j < 8 + C.size, Represents T C ∧ Represents (¬T) {C with output := j}
```

with `T(u,v) = (1981).testBit (4*u + v)` on `Fin 4 → Fin 4` — row masks 13, 11, 7, 0. The input is
`oneEach u v` (`PEqualNP/Defs/Represents.lean`), i.e. `Fun n => decide (i = u) ++ Fun m => decide (j = v)`:
for `n = m = 4` that is 8 one-hot bits `u₀..u₃, v₀..v₃` and 16 valid rows, and wires are numbered
`0 .. 8 + size - 1`, which is what `C.output < 8 + C.size` checks.

## What is measured

| Claim | Value | Script |
|---|---|---|
| `T` by summing its 9 cells | 9 ANDs + 8 ORs = 17 gates | — |
| `T` by factoring the matrix rows (`cᵢ = uᵢ ∧ rowmaskᵢ`) | **10 gates** | `min16.py` |
| `¬T` (`(u0∧v1)∨(u1∧v2)∨(u2∧v3)∨u3`) | **6 gates** | `min16.py` |
| both in one circuit | **16 gates, replays exactly** (`T`@17, `¬T`@23 of 24 wires) | `min16.py` |
| "is 15 enough for the shared problem" | open; CNF 1,246 vars / 16,228 clauses, unresolved in ~20 min by cadical195 and kissat404 | `sat15.py` |

`min16.py` is the decisive one: it replays the 16-gate circuit against all 16 rows and asserts both wires.

## Why the gap is structural

The posted bound of 15 is exactly one below a verified construction, and the two halves share **nothing** in
that construction (`T` lives in the row-factored half, `¬T` in three cells plus `u3`). A 15-gate answer would
have to make them share a subcircuit. That is a covering problem about shared unions, and it is the same
obstacle recorded for `L-meta-42692`, whose two taps must be shared wires rather than separable ones. It is
not the frontier engine's lane either: the engine bounds a single-output frontier at `cap ≤ 8`
(`analysis/frontier-engine/`), while this claim needs 8 + 1 wires simultaneously.

Search notes: `sat15.py G [solver]` builds the two-output CNF for exactly `G` gates (inputs
`0..7`, gate `g` reads two distinct wires below `8+g`), requires at least one wire equal to `T` and one equal
to `¬T`, and prints the gate list on SAT. Extra gates beyond a circuit's own size can always be filled with an
AND or OR of two distinct existing wires, so "exactly `G`" loses nothing. The instance is small but is a
circuit-synthesis UNSAT with no symmetry breaking, which is the shape CDCL stalls on.
