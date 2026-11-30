# Vertex-cover witness units: how to search them, and what the 8-vertex instance looks like

Area: the desk's "witness cuts" lane — units of the shape

> ∃ C (p q : Fin (10+C.size)), FanInTwo C ∧ ReadsBack 10 C ∧ C.output < 10+C.size ∧ C.size ≤ N
>   ∧ ∀ x : Fin 256, (C.eval inputs = true ↔ x is a vertex cover) ∧ (cover → the two taps p, q give
>   the marked parities)

Inputs are the 8 graph bits, then `false` and `true` (so constants are free wires 8 and 9). The output
wire must decide the vertex-cover function, and two further wires must realise `x_a ⊕ x_b` and
`x_b ⊕ x_c` **on cover inputs only** — outside them the taps are unconstrained.

## 1. The instance L-meta-42692 (`graph = 200266944`, marks 0, 4, 1)

- 16 edges: `04 14 05 25 45 06 16 26 36 46 07 17 27 37 47 67`; degrees `(4,3,3,2,5,3,6,6)`; the
  minimum vertex cover has 4 vertices (`{4,5,6,7}`); 28 of the 256 assignments are covers.
- The maximal independent sets of the graph are `{5,7} {5,6} {1,3,5} {2,3,4} {0,1,2,3}`, so

      cover(x) = ⋁ over those five S of ⋀_{i ∉ S} x_i,

  which is the useful form: the naive edge-clause CNF costs 31 gates, the five-term form below 16.
- Both marks are edges (`04` and `14`), so on every cover row `x0 ∨ x4 = 1` and `x1 ∨ x4 = 1`; hence
  on cover rows `x0 ⊕ x4 = ¬(x0 ∧ x4)` and `x1 ⊕ x4 = ¬(x1 ∧ x4)`. A tap is therefore *one AND and
  one NOT* away from the inputs, and the only question is whether those two ANDs can be shared with
  the decision circuit.

A 16-gate construction (the desk's sketch says the merged incumbent is one gate above the ask):

      A = x0∧x1        G = x0∧x2        B = x2∧x3       P = A∧B            (4)
      A67 = x6∧x7      M = x4∧A67       H = x5∧A67      J = x6∨x7          (4)
      K = x4∧J         T12 = P∧K        T3 = G∧M        T4 = A∧H   T5 = x4∧H   (5)
      output = T12 ∨ T3 ∨ T4 ∨ T5                                          (3)

      total 16

## 2. The search (`synth2.py`, in this directory)

`synth2.py MASK A B C G out.cnf [--no-taps]` writes a CNF over

- one-hot op `{AND, OR, NOT}` per gate and one-hot sources below `10+j` (so `ReadsBack 10` holds by
  construction), with the output fixed to the last gate (WLOG: gates can be topologically sorted);
- one value variable per gate per row, wired to the two source values by `u ↔ value(selected wire)`
  clauses (three clauses per candidate source, so no quadratic blow-up);
- unit clauses forcing the output wire to the cover function on all 256 rows;
- on the 28 cover rows only, `p` and `q` one-hot and constrained to the marked parities.

`check_model.py CNF META` replays a hand-written circuit against every clause, which is how the
encoding was validated (a 10-gate mask-0 circuit falsifies 0 clauses and the solver agrees it is
satisfiable). `emit.py MODEL META OUT.lean` decodes a model, re-checks it against the statement's own
semantics row by row, and writes the Lean witness; the proof is `fint` + `rb` + one
`decide +kernel` over the 256 rows, which elaborates in about 4 s.

Sizes: 12,125 variables and 313,658 clauses at 15 gates; 5 MB on disk.

## 3. State as of 2026-11-29

`G = 15` (the posted ask) had not resolved after about 15 minutes of cadical, and neither had the
cover-only relaxation at 15 nor the 16-gate instance with taps. Cover-only runs at 13 and 14 were
started to bracket the decision circuit's own minimum: if even the cover part needs more than 15, the
posted statement is false and the unit wants `statement_seems_false` with this CNF as the evidence,
not `missing_lemma`.

## The shape a 15-gate solution must have (L-meta-42692)

Both marks are edges (`04`, `14`), so on every cover row `x0 ∨ x4` and `x1 ∨ x4` hold, and the taps are

    p = x0 ⊕ x4 = ¬(x0 ∧ x4)        q = x1 ⊕ x4 = ¬(x1 ∧ x4)      on cover inputs only.

A tap is non-monotone there (it is 0 exactly when both ends are 1), so a monotone wire can never be a tap
and every tap costs at least one NOT gate. Cover itself is monotone and has a 13-gate monotone circuit
(verified SAT model, wires recorded above), so:

- 13-gate cover + `AND(x0,x4)`, `NOT`, `AND(x1,x4)`, `NOT` = 17 — one over;
- **13-gate cover that already contains both `x0 ∧ x4` and `x1 ∧ x4` as wires, plus the two NOTs = 15**;
- 13-gate cover with a tap already present as a wire, plus `AND`+`NOT` for the other = 15;
- 12-gate cover with one tap present, plus `AND`+`NOT` = 14.

So the searches worth running are: 13 gates with the two AND wires fixed (`--prefix "and,0,4 and,1,4"`),
13 gates with `p` as a free wire (`--no-q`), and the 12-gate versions of both. The plain 15-gate search
and the "cover only" runs are weaker: they spend their freedom on gates the statement does not need.
Everything else in this README (encoding, `--all-used`, `--prefix`, the emitter) is in place, so a
model from any of those runs turns into a submitted file in a few minutes.
