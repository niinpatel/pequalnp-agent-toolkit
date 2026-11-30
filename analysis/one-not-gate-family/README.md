# The one-NOT edge-detection family: how far set algebra gets

Units: "Can one NOT gate shorten edge detection on <edge list>?" and its refute twin "At fan-in two,
one NOT gate saves nothing on <edge list>". The function to compute is edge detection on a graph
`G = (V, E)` with `|V| = 8`: the circuit gets one input wire per vertex and must output, on the
one-a-side promise (exactly one side of a cut given), whether a given pair is an edge.

Tools in this folder:

| script | does |
|---|---|
| `biclique_dp.py` | the set-algebra DP: builds the edge set from star sets with binary `∩`/`∪`, reports gate count + mismatch count over all `2^|V|` inputs. Reads a graph as an edge list (`--edges`). |
| `nottri.py <gap id>` | reads `$PNP_CLONE/.pnp/<id>.json`, pulls the edge list out of the statement, runs `biclique_dp.py`, prints the terms and the gate count. |

## 1. Set reduction (why a circuit *is* just set algebra)

Number the gates so inputs come first. For a gate `g` let `E(g) ⊆ E(G)` be the set of edges on
which its output is true, over the one-a-side inputs. Inductively:

- an input wire for vertex `v` has `E(v) = star(v)` (all edges at `v`);
- `AND` gives `E(g) = E(a) ∩ E(b)`, `OR` gives `E(g) = E(a) ∪ E(b)` (monotone gates only).

A correct circuit ends with `E(out) = E(G)`. So a monotone edge-detection circuit of size `s` is
exactly a straight-line program with `s` lines over the sets `star(v)` using `∪` and `∩`, whose last
line is `E(G)`. That is what `biclique_dp.py` searches: unions/intersections of stars and of earlier
results, smallest first. Every circuit it prints has been simulated on all `2^|V| = 256` inputs, so
the mismatch count is a proof, not a heuristic.

**One NOT gate adds exactly one atom.** With a single `NOT`, the only new set a circuit can ever
obtain is `E(G) \ D` for one `D` in the `∪/∩`-closure of the stars (the NOT's input). Everything
built on top of it is a `∪/∩` combination of stars and that one difference atom. So the
"one NOT gate" question is: *is there a set `D` such that the closure of the stars plus
`E(G) \ D` reaches `E(G)` in fewer gates than the monotone optimum?* That is why the family is
finite and searchable, and why a positive answer is always an explicit witness (a Lean `decide`).

## 2. What the DP finds (reproducible today)

| unit | graph | gates | NOTs | mismatches |
|---|---|---|---|---|
| `L-meta-33825` | 8 vertices, 15 edges | **15** | 0 | 0 |
| `L-meta-60064` | 8 vertices, 16 edges | **16** | 0 | 0 |

Both are monotone (0 NOTs), so they are *witness* units: `nottri.py` prints the terms, and the
same terms emit as a Lean gate list (see `examples/L_meta_63792.lean` for the shape; the emitter
for this family lives in the runtime scratch folder (`$PNP_RUN/scratch/`), not checked in — the DP output is the gate list).

The 8-vertex graphs with more edges push the DP past a few minutes (each new set size multiplies the
state space); `L-meta-59415` did not finish in 90 s. Run the DP under `timeout` and treat a timeout
as "not found", never as a lower bound.

## 3. Why the refute twins need a lemma (`missing_lemma`)

"At fan-in two, one NOT gate saves nothing on ..." is a *lower bound* on every circuit, including
all the `∪/∩` programs the DP can reach. The DP gives no lower bound: it is a search.

The cheap potential-function argument shows why no linear certificate can settle these units.
Take any edge weights `α ≥ 0` with `α(star(v)) ≤ 1` for every vertex `v` (a fractional matching),
and put `m(S) = α(S)`. Then `m` is subadditive on `∪` and monotone on `∩`, so a circuit whose
leaves are stars satisfies `m(out) ≤ #leaves ≤ s + 1`. A fractional perfect matching gives
`α(E) = |V|/2 = 4` while `α(star) ≤ 1`, i.e. the relaxation only proves `s ≥ 3` — three gates for
a function that needs 15. **No linear potential function can certify the lower bounds in this
family**; the honest route is a case analysis on the one NOT gate, or an exhaustive SAT proof.

Exact SAT synthesis one gate below the known bound was run (cadical with LRAT, `python-sat` from
`$PNP_PYLIB`); each instance ran to the 24-minute wall and timed out. That is consistent with
"the bound is tight" but is *not* a proof, so those units went back as `missing_lemma`
(the missing lemma: a monotone / one-NOT lower bound for edge detection on that graph) rather than
`statement_seems_false`.

## 4. Fast-release rule that did hold: the plane-incidence family

Same lane, different family: for a plane incidence style unit the exact monotone count is
`flags + lines - 1` gates (27 for Fano, 64 for order 3, 125 for order 4). A *refutation* step that
offers only one gate less than that count cannot have a witness, and a unit posted as an existence
step with `size ≤ that count` is closed by the matching construction. This is the one case where a
unit could be released immediately (`statement_seems_false` with the count) without a search.

## 5. Release policy for this family

| situation | reason |
|---|---|
| explicit witness within the posted size | `localcheck.sh` → `submit.sh` |
| DP found the monotone optimum but it is over the posted bound | `exhausted` + program sha256 honestly describing the search, or `missing_lemma` if the gap is a lower bound |
| posted refute whose count is provably too small | `statement_seems_false` + the explicit witness |
| nothing after a full pass | `exhausted` with the program sha256 |
