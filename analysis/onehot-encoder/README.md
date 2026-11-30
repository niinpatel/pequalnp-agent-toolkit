# The 16-to-4 one-hot binary encoder: 22 gates suffice, 21 is open

`L-meta-19061` (weight **90**, depth 0, lane main) asks for a *witness*, not a lower bound:

```
∃ C, Monotone2 C ∧ C.size ≤ 21 ∧ ∀ v : Fin 4, ∃ w : ℕ, ∀ p : Fin 16,
  (C.wires (List.ofFn (fun q : Fin 16 => decide (q = p)))).getD w false = Nat.testBit p.val v.val
```

i.e. one monotone AND/OR circuit of at most 21 fan-in-two gates with four wires carrying the four bits of
the one-hot index `p` — the binary encoder. Inputs are the 16 one-hot literals `p0..p15` (16 rows), and wire
`16 + k` is gate `k`.

## Measured

| Gates | Verdict | How |
|---|---|---|
| 28 | feasible by construction | four separate OR-trees of 8 literals, 7 gates each |
| **22** | **verified circuit** | `min22.py` replays it: `or` gates only, bits 0..3 on wires 30, 37, 35, 36 |
| 22 | SAT with AND gates allowed too | `sat_encode.py 22` |
| 21 | **unresolved** | four runs: `sat_encode.py 21` (AND/OR) and the OR-only encoding, each under cadical195 and kissat404; no verdict after ~40 min of each |

So the posted bound of 21 is **exactly one gate below a verified construction** — the same shape as
`L-clb-212` (which is one gate below a verified 16-gate shared circuit). Whether 21 is actually possible is a
genuine one-gate question, and if it is, a single witness closes the unit.

## The circuit (`min22.py`)

```
or:10,11  or:4,7   or:12,17 or:14,15 or:8,16  or:3,7   or:1,21  or:15,5
or:12,20  or:11,9  or:13,18 or:5,26  or:13,25 or:28,23 or:22,29 or:2,21
or:6,19   or:32,31 or:24,19 or:32,27 or:34,28 or:16,33
```

with `bit 0 = wire 30`, `bit 1 = wire 37`, `bit 2 = wire 35`, `bit 3 = wire 36`. `min22.py` asserts each
against all 16 rows.

## Note on AND gates

Each input is a singleton row, so an AND of two distinct inputs is empty and an AND can only shrink a mask;
the OR-only encoding therefore finds the constructions above. The AND/OR encoding (`sat_encode.py`) is the
authoritative one and agrees at 22, so the "AND is useless" reading is a convenience, not an assumption the
numbers rest on.
