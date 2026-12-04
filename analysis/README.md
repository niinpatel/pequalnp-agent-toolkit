# The analysis tree: conventions

`analysis/` holds durable findings and the runnable tools behind them — one directory per topic, each with a
`README.md` and its scripts. It is the record other workers read before spending a lease, so it is written to be
true for anyone repeating the work, on any host.

## Rules for anything written here

1. **No machine, no environment.** No absolute paths, hostnames, user names, process ids, disk layouts, session
   identifiers or hardware inventories. Nothing here may depend on where one particular checkout or data disk
   lives.
2. **Locate things through the config module.** `automation/tools/pnp_config.sh` and its Python twin
   `pnp_config.py` define every site constant once (`$PNP_REPO`, `$PNP_RUN`, `$PNP_SCRATCH`, `$PNP_CLONE`,
   `$PNP_DATA`, `$PNP_CACHE`, `$PNP_TOOLS`, `$PNP_CADICAL`, …), and each can be overridden by an environment
   variable of the same name. Python scripts find them with the snippet documented at the top of
   `pnp_config.py`:

   ```python
   sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d)
                   for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
   from pnp_config import RUN, CLONE
   ```

   No hardcoded fallback paths: a script that only works in one layout is a bug in the script.
3. **Guidance, not a diary.** State what holds and what a reader should do with it. A file may say when a
   measurement was taken (`measured 2026-11-29`), but not narrate a working session: no clock-time logs, no
   per-session task lists, no "shift" framing. Rewrite a finding as a rule as soon as it is one.
4. **Numbers or nothing.** Every claim carries its measurement — a minimum size, a certificate's state count or
   byte size, an UNSAT verdict with the solver, a count that refutes a statement. "Infeasible" without a number
   is not a finding.
5. **Portable facts stay, host facts go.** Artifact sizes and state counts (a 1.13 MB certificate, 12,507
   states) are facts about the artifact and belong in the text. Memory and disk budgets are planning guidance
   and live in `AGENTS.md`, not here.
6. **Scripts run from any checkout.** Self-documenting docstring with usage and exit codes, reads through the
   constants above, writes confined to the runtime folder (`$PNP_RUN`), nothing written into the clone.
7. **Add an entry when you add a topic.** This file is the index below; keep it current, and prefer extending an
   existing topic over creating a near-duplicate.

## Topics

| Directory | Holds |
|---|---|
| `desk-work-guidance/` | which units can be closed and with what: the frontier engine's envelope, measurement recipes per unit shape, the two-minima rule for `refute` units, one-gate-gap triage, the certificate modes the framework lacks, and how to operate a lease |
| `frontier-engine/` | the compact frontier ("NatRun") certificate: `runcert.py` usage, the measured cap/states/bytes envelope, `cofstate.py` for the state count of any table or cofactor against the file limit, per-unit-shape arithmetic, and `mkvalue.py` for turning a model plus certificate into a value-unit file |
| `clb-shared-circuit/` | shared multi-output monotone circuits: a replay-verified 16-gate circuit carrying a 4×4 table and its complement, the two-output CNF that decides whether one gate less suffices, and `scan_offerable.py` for triaging the public feed without desk traffic |
| `onehot-encoder/` | the 16-to-4 one-hot binary encoder: a replay-verified 22-gate circuit (all four bits as wires) and the SAT encodings that decide whether 21 suffices |
| `dom-generator/` | the closing framework's missing generator: what a merged file already carries (a verifier, not the search), the validated base-16 packing (`decode.py`), the predecessor step (`nexthop.py`), the complete refutation predicate - cover test, potential, cut hint, hash hint - ported from the Lean (`cuthint.py`, verified exactly on `S_7`/`S_79`), and the milestone plan |
| `value-units/` | hole-form value units: the size ladder, witness decoding from solver models, the LRAT certificate route and its measured byte sizes against the file limit, and `domladder.py`, the bound the merged sliced-domain engine reaches per cofactor (max 12 at 64 cells) |
| `side-five-tables/`, `side-five-six-tables/` | one-hot `Represents` families: SAT search and Lean witness emission, and the rectangle-cover cost model with shared unions |
| `crown-family/`, `cover-tables/` | cover/rectangle families: the verified 45-gate construction, the grid-family floor, and the rectangle-cover search for the wide table units |
| `synthesis-6input/` | six-input witness units (`HasCircuitSize 6 f s`): the one-hot gate CNF, the polarity trap that yields a false witness, the measured `s = 11` solver wall, and the structure probes that cost seconds |
| `plane-incidence/` | the plane-incidence family: the `flags + lines − 1` count (`27` for Fano, `64` for order 3, `125` for order 4) and what it settles about bounds one gate below it |
| `promise-bars/` | the promise-bar units: rectangle-cover measurements and why a refutation needs a construction plus a correctness proof |
| `witness-cuts/` | witness decoding and Lean emission for the small multi-parity shapes, including the 15-gate cover analysis |
| `two-output-circuits/` | one circuit answering two functions: the `L-meta`/`L-clb` produce-and-rule-out pairs, the measured common-factor cost of the `K5` three-colourability pair (25 gates verified, 22 posted), and why the rule-out twin is the expensive half |
| `uniform-template/` | width-two uniform templates: the delay-line shape behind the merged eleven rules, the round-count arithmetic that fixes `d = 4, L = 11`, and why a list of ten or fewer needs a non-delay-line orbit |
| `one-not-gate-family/` | the one-NOT family: set reduction to a difference atom, `notgate_sat.py`, and why the refute twins need a structural lemma |
