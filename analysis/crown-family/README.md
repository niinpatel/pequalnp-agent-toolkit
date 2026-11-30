# The crown ladder: `RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) k`

Unit shape (one per n, "calibration" units, no claim attached by the desk):

```lean
PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 13 => decide (u ≠ v)) 44
```

i.e. *some* AND/OR fan-in-two circuit of at most 44 gates represents the crown on 13 + 13 inputs. The
crown is the complete bipartite graph minus the perfect matching, and `Represents` only constrains the
169 one-hot inputs (exactly one left and one right vertex on), never the other `2^26 - 169`.

## What the desk holds, reproduced

`build45.py 13` builds the desk's construction and verifies it on all 169 inputs: **45 gates, 0
mismatches**. Its shape, which is the whole content of the problem:

```
p_i = x_i ∨ y_i                                 13 gates   (the diagonal atom)
R_r = OR of p over grid row r                    9 gates   (12 indices on a 3 × 4 grid)
C_c = OR of p over grid column c                 8 gates
p_12 alone in its own row, no column
f = T2(R_0,R_1,R_2,p_12) ∨ T2(C_0..C_3)          7 + 7 + 1
```

Why it is right: two distinct indices differ in grid row or in grid column; the alone index differs
from every grid index by row. Why the two thresholds cannot be merged into one: two atoms in the same
column but different rows are caught only by the row dimension.

## The 44 question

Exhausting the whole shape — `rows × cols + singletons`, every placement of the atoms, threshold-2 by
prefix chains *or* by halving — gives **45 as the floor for n = 13**: with `p` atoms in an `r × c`
grid and `s = 13 - p` alone, the cost is

```
(p - r) + (p - c) + T2(r + s) + T2(c) + 1 + 13,      T2(2)=1, T2(3)=4, T2(4)=7, T2(5)=11
```

minimised at `r=3, c=4, p=12, s=1` → 9 + 8 + 7 + 7 + 1 = 32, plus the 13 atoms. Three dimensions are
worse (13 atoms give a smaller partition anyway, and each extra dimension costs a threshold and an OR);
one threshold per dimension needs the group-sets of the atoms to form an antichain, and 13 atoms need
6 groups that way, which is far more expensive.

So a 44-gate circuit, if it exists, is **outside every grid shape** — this is the useful negative. It
does not rule 44 out: nothing here is a lower bound for general circuits.

## Tools

| script | does |
|---|---|
| `build45.py [n]` | builds and verifies the best grid construction; prints its gate list |
| `emit_crown.py <id> <model> <s>` | decodes an atom-space SAT model, expands the atoms, verifies on the `n²` one-hot inputs, writes the Lean witness into the clone |
| `../value-units/` (scratch) | `gennot_rows.py` — the `enc2` CNF mirror with an explicit row list, used to search the atom space |

Search spaces that were tried on 2026-11-29 and did not settle it: cadical directly on
the atom-space CNF (`n = 13`, `s = 31`, 2.7 M variables, 853 k clauses) for 20+ minutes, and a
min-conflicts stochastic search (`sls.py`) over the same space. Both are worth re-running with more
time; neither found a 44-gate circuit, and neither proves there is none.
