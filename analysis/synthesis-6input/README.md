# Exact synthesis for six-input witness units

The `L-meta` units of the shape `HasCircuitSize 6 f s` ask for **one explicit circuit**: a gate list of at
most `s` AND/OR/NOT gates of fan-in two that computes a posted 64-row table.  This topic holds the direct
route (one SAT instance) and its measured limits.

## 1. The encoding

`synth.py` emits the standard one-hot gate CNF for `n` inputs and `s` gates:

- wires `0..n-1` are the inputs, gate `j` produces wire `n+j`, the output is the last gate (gates can be
  topologically sorted, so this loses nothing);
- per gate: a one-hot op selector over `{and, or, not}` and a one-hot pair of source wires below `n+j`
  (backward references only, so no gate can read a wire it does not yet produce);
- per row and per gate: the Tseitin equivalence for the selected op.

Size at `n = 6, s = 11`: **1,363 variables, 570,666 clauses**.

## 2. The polarity trap (it costs one run)

The op constraints must be written as equivalences in the *right direction*:

| op | clauses |
|---|---|
| `o = A ∧ B` | `(¬o ∨ A)`, `(¬o ∨ B)`, `(o ∨ ¬A ∨ ¬B)` |
| `o = A ∨ B` | `(o ∨ ¬A)`, `(o ∨ ¬B)`, `(¬o ∨ A ∨ B)` |
| `o = ¬A` | `(¬o ∨ ¬A)`, `(o ∨ A)` |

With the AND pair written as `(A → o)` instead, the instance stays satisfiable and the solver returns a gate
list that is wrong on **19 of 64 rows** of table `18383428765057216224` — a silent false witness.  Always
replay the model over all `2^n` rows before anything else: `verify.py` does exactly that and also reports
which gates the output wire actually depends on, so unused gates can be dropped.

## 3. What the solver does with it

Measured 2026-12-04 on table `18383428765057216224` (42 of 64 rows true; not monotone in any input, not
symmetric in the input set, not affine, so there is no structural shortcut), `s = 11`:

| solver | phases | verdict in 20 min |
|---|---|---|
| cadical153 | all false | no verdict |
| cadical153 | random | no verdict |
| glucose4 | all false | no verdict |

So `n = 6, s = 11` is past what a monolithic one-hot CNF settles quickly, whatever the phase policy.  The
useful reading is about the *unit*, not the solver: a witness unit whose record carries
`answer_known: false` next to "the source circuit uses 12 gates, pruning and single-gate substitution did not
lower that count" is a coin flip between an 11-gate circuit existing and the posted bound being false.  It is
not the "one gate below a construction you can write down" shape of §4 of `desk-work-guidance`; triage it as
an open exact-synthesis instance.

## 4. Cheap structure probes first

Before any solver call, spend the seconds that rule the easy constructions in or out: minterm count, per-input
monotonicity in both directions (a table monotone in every input is reachable with AND/OR alone and is far
easier), symmetry on Hamming weight, and whether the table is affine.  For the table above all four come back
negative, which is what makes the instance hard.

## Usage

```sh
python3 synth.py 11                 # SAT for 11 gates; prints a JSON gate list or UNSAT
python3 verify.py gates.json        # replays all 2^n rows, reports mismatches and unused gates
```

Environment: `SOLVER` in `{cadical153, glucose4, minisat22}`, `PHASE` in `{false, random}`, `OUT` for the JSON
path, `ROUNDS` for phase-randomised retries.  `PYTHONPATH` must reach `python-sat` (`$PNP_PYLIB`).
