# L-meta-20579 (32x32 "bars-k5" graph, at most 170 gates): why a rectangle cover is not enough

The unit asks for a fan-in-two AND/OR/NOT circuit of at most 170 gates that represents a 32x32 table
on the 1024 one-row/one-column inputs (`Represents`), with a 180-gate construction known and 65
search shards keyed by the NOT output mask. Measured on 2026-11-29:

- the table has **411 ones** out of 1024 cells, all 32 row patterns distinct, row degrees 4-21;
- the standard construction is an OR over complete bipartite rectangles `A x B` inside the ones:
  `OR_A` costs `|A|-1`, `OR_B` costs `|B|-1`, one AND each, and `k-1` for the final OR, so a cover
  costs `sum(|A|+|B|) - 1` when the row sets and column sets are shared;
- a cost-aware greedy over the 1453 maximal rectangles (row subsets of size 1-3, closed both ways)
  plus redundancy removal reaches **340 gates** at best (41 rectangles) — twice the 170 asked for.

So the target is not reachable by covering the ones with rectangles. The reason: the constraint is
only on *one-hot* inputs, and there `x_i ∧ x_j = 0` for `i ≠ j`, so terms that mix a row OR with a
column OR are legal (`x1 ∨ y2` accepts the whole row 1, the whole column 2, and `(1,2)`), and those
"cross" terms cover regions a rectangle cover cannot. The 180-gate construction in the desk's
description is of this kind ("bars"), and the 170-gate target presumably needs a sharper bar
decomposition plus NOT gates. A bare CNF over 64 inputs, 1024 rows and 170 gates is out of reach
(about 6e5 variables and 1.4e8 clauses at the linear source encoding), so this needs the family's own
constructor, not a generic SAT call.
