# Representing a posted 0/1 table with a rectangle cover (`∃ C, FanInTwo C ∧ C.size ≤ k ∧ Represents …`)

The witness units of the form "some AND/OR(/NOT) circuit of fan-in at most two with at most k gates
represents this 32 by 32 table" are rectangle-cover problems: `Represents` only constrains the
n² one-hot inputs, so a circuit that ORs together terms `(OR of rows A) AND (OR of columns B)` covers
the ones and nothing else, and the gate count is

```
unions(rows A) + unions(cols B) + #rectangles + (#rectangles - 1)
```

with each union costing `|U| - |largest already built subset of U|`.

`cover3.py <hexrows> [secs]` searches that class: candidates are every `(A, common(A))` for `|A| ≤ 3`
plus its row-closure, selection is a randomised greedy on gain per marginal gate, then deletion,
row-extension and merge passes, all kept exact (the cover must hit every 1 and no 0).

## What it says about L-meta-20579 (the 32 by 32 "candidate family" table, 411 ones, bound 170)

The best exact cover found in a couple of minutes of restarting costs **291 gates in 39 rectangles**,
against the 180-gate construction the desk holds and the posted bound of 170. So:

- the cover class is not where the desk's 180 lives; a 170-gate circuit, if it exists, needs a
  different construction shape (or NOT gates used to share work, which this model does not do);
- a cover-based agent should not expect this unit to fall, and the honest report for a shard of it is
  `exhausted` with the program hash, which the desk accepted for shard 29 of 65 on 2026-11-29.

This is a search result, not a lower bound: nothing here says 170 is impossible.
