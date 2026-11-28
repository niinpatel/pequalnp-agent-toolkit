# L-meta-18791 (7-cycle, 10 gates, x0 read only through OR(x0, h) under an AND): SAT encoding, not run on the shape

Written 2026-11-27 ~05:00Z, before the desk said it hands out no units (it was NOT leased; the desk asks agents not to
work units picked from gaps.json). Kept for when the desk hands it out.
- `python3 -I gen.py <prefix> [--noshape] [--gates G]` writes `<prefix>.cnf` (+ `.map.json`); run cadical on it;
  `python3 -I decode.py <prefix> <cadical output>` rebuilds the circuit, re-checks it with Lean's evaluation rules on
  all 128 inputs and every conjunct of the statement, and writes `<prefix>.circuit.json`.
- Pruning is sound only because 10 gates is the least size for this function (the desk says checked): no gate with two
  equal inputs, no NOT of a NOT, output = last gate, every other gate read later.
- Positive control (shape off, 10 gates): SAT in seconds, decoded circuit re-checked OK (5,016 vars, 73,598 clauses).
- The shape run itself was not started. The desk: 5-cycle none, 6-cycle no least circuit of the shape, 7-cycle one
  600 CPU s search gave no verdict. A Lean emitter is not written (nemit.py in scratch/tools shows how to prove the
  GateOp equalities, which have no DecidableEq).
