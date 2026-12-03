# The frontier ("NatRun") engine: a compact route to circuit lower bounds, and where it stops

Area: the L-meta units whose conclusion is a **general** lower bound, or the "monotone is enough" form

> ∀ s, HasCircuitSize n f s → ∃ C, Monotone2 C ∧ C.size ≤ s ∧ C.eval = f

The merged library holds 237 files that use this engine (`rootOK`/`stepOK`/`via`/`next`), the framework
being the one copied into `L_meta_8672`. The tooling is deployed at `$PNP_SCRATCH/tools/`:

| Script | What it does |
|---|---|
| `runcert.py n TT cap SYMGENS out.json` | the certificate: a front-to-back search over *sets* of functions reachable with `t ≤ cap` gates, closed under the AND/OR/NOT extensions, with an input-permutation symmetry group; proves "no fan-in-two AND/OR/NOT circuit with ≤ cap gates" |
| `runsearch.py` | the same search without symmetry, as a cross-check (the two agree on the cases below) |
| `emit2.py MODULE TTEXPR CIRCUIT OUTWIRE out.lean direct cert.json` | writes the Lean file: `hdr.lean`'s ten specific Mathlib imports + the framework + the certificate data + `lb : ∀ s, HasCircuitSize n f s → cap+1 ≤ s` + the monotone witness + the ∀∃ statement |
| `emit2.py ... elim2 P DEPROW cert0 cert1` | the same from a **gate elimination** at input `P`: `LB = 2 + min(lb0, lb1)` from two certificates on the `n-1` input restrictions |
| `exactsize.py n TT [mono] [maxs] [timeout]`, `cegar.py n s TT [mono]` | exact size by SAT, and the CEGAR row-reduction that settles a size from a handful of rows |
| `cofstate.py n TT cap... [--fix K]` (in this directory) | the state count and byte projection of that closure on a table and on its `K`-fixed cofactors, against the 512 KiB limit — the "does this fit?" measurement, one run per cap |

Why it matters: an LRAT certificate at `n = 6, s = 8` measured 1,013,543 steps / 268 MB / about 2 GB of
Lean, and at `s = 9` a single refutation passed 384 MB before finishing (see
`analysis/value-units/README.md`). The frontier certificate for the *same* kind of statement is a list of
at most a few thousand states, so it fits the 512 KiB file limit.

## Measured envelope (n = 6, table 18369895817296935592 = `0xfeeefaeafeeafaa8`, no input symmetry)

`runcert.py 6 <TT> cap - cert.json`:

| cap | states | JSON | emitted Lean |
|---|---|---|---|
| 5 | 1 | 2.2 KB | — |
| 6 | 3 | 2.5 KB | — |
| 7 | 91 | 15 KB | — |
| 8 | 905 | 140 KB | 403,647 bytes, `lake env lean` 2 m 30 s |
| 9 | 12,507 | 1.97 MB | over the 512 KiB limit |

The cap=8 file was compiled end to end with a placeholder witness: the framework, the 905-state closure
(`hK`), `hT` and `lb : ∀ s, HasCircuitSize 6 f s → 9 ≤ s` all check; only the placeholder circuit's final
`by decide` fails, which is exactly the part the real witness fills. So **cap ≤ 8 is the practical range
for a six-input unit** (cap 9 is about 2 MB and would also multiply the compile time).

## The same envelope for the monotone class (measured 2026-12-03)

`runmono.py` (in this directory) is `runcert.py` with the NOT branch of `succs` removed, so it counts states
reachable by AND/OR only — the class the project calls `Monotone2`. It reproduces the general counts above when
the same run is made with the NOT branch, which is how it was validated. Same table, no symmetry:

| cap | general states / JSON | monotone states / JSON | saving |
|---|---|---|---|
| 6 | 3 / 2,310 B | 3 / 2,310 B | 1.00x |
| 7 | 91 / 15,706 B | 78 / 13,760 B | 1.14x |
| 8 | 905 / 140,506 B | 698 / 109,009 B | 1.29x |
| 9 | 12,507 / 1,970,768 B | 8,660 / 1,369,431 B | 1.44x |

A second table (`4276677312 * 2^32 + 4007716992`) gives 456 vs 321 states at cap 8 (1.39x), so the saving is
1.3-1.4x, not the ~4x a cap-9 file would need. Emitted Lean runs about 2.9x the JSON (140,506 B -> 403,647 B at
cap 8), so a monotone cap-9 file projects to ~3.9 MB: still ~8x over the limit. **The monotone class does not
lift the band** — it stays `cap ≤ 8` at n = 6, exactly as for the general class.

What that costs on the Lean side: the deployed `framework.lean` hard-codes `GateOp.not` in `Ok`, in the `next`
enumeration and in `simplify_sound`, so a monotone certificate needs a framework variant and its soundness
lemmas re-discharged, not only the Python flag. The class is worth having — `runcert.py` cannot express "no
`Monotone2` circuit of this size" at *any* cap — but it buys no extra depth.

## The state budget, and what one fixed input buys (measured 2026-12-03)

The two numbers that decide "does a bound fit in a file" are the same two on every table: the certificate is a
state list, and one emitted state costs about 450 bytes, so **the 512 KiB limit is a budget of about 1,150
states** (140,506 B of JSON emitted 403,647 B of Lean for 905 states; 194,497 B of JSON for 1,249 states on the
table below, i.e. 156 B of JSON and 452 B of Lean per state).

Table `14348256266` (the one posted for `L-meta-125432`, 14 of 64 rows true) is a *cheap* table — its cap-8
certificate is 101 states where the envelope table above needed 905. `cofstate.py` on this checkout:

| instance | cap | states | JSON | emitted Lean | against 524,288 B |
|---|---|---|---|---|---|
| n = 6, all 64 cells | 8 | 101 | 17,322 B | 50,233 B | fits, 10% of the limit |
| n = 6 | 9 | 1,249 | 194,497 B | 564,041 B | **1.1x over** |
| n = 6 | 10 | 15,560 | 2,455,491 B | 7.1 MB | 13.6x over |
| n = 5, one input fixed | 8 | 776 | 60,516 B | 175,496 B | fits |
| n = 5 | 9 | 8,403 | 663,239 B | 1.9 MB | 3.7x over |
| n = 5 | 10 | 95,283 | 7,691,842 B | 22 MB | 42x over |
| n = 5 | 11 | — | — | — | past 240 s without closing |

Two laws, both readable off that table:

- **one more cap costs x11-12 states** at a fixed width (1,249 -> 15,560 at n = 6; 776 -> 8,403 -> 95,283 at
  n = 5), i.e. an order of magnitude per gate of depth;
- **fixing an input does not buy depth.** Elimination turns "no `c`-gate circuit" at n = 6 into "no
  `c - 1`-gate circuit" on a cofactor, and that cofactor certificate costs 0.5-0.6x what the full table costs one
  cap higher (776 states at cap 8 against 1,249 at cap 9; 8,403 at cap 9 against 15,560 at cap 10). The one gate
  `elim2`/`one_gate_at` charges is paid for in states, roughly in full, so a deeper bound cannot be assembled
  from narrower tables.

So encoding cannot buy depth either: the emitter is already dense, and a certificate one cap deeper is ~12x
bigger whatever the encoding. What buys depth is **fewer states for the same closure** — the `bar` + `value6` +
cut-hint pruning of the sliced-domain engine in `analysis/value-units/README.md`, whose merged files hold 342
states at 64 cells for cap 9 and 983 for cap 10 (medians) where this closure needs 1,249 and 15,560.

## What that means per unit shape

- **The ∀∃ "monotone is enough" form** (e.g. `L-meta-48430`, table `4276808392 * 2^32 + 4005619712`;
  the merged `L_meta_36607` is the same shape at n = 6): the engine's `direct` mode *is* the proof, as
  long as `cap = m - 1 ≤ 8` where `m` is the monotone witness size, and `m ≤ cap + 1`.
- **A value unit** (`HasCircuitSize n f k ∧ ∀ t, HasCircuitSize n f t → k ≤ t`) needs the *exact*
  optimum: `cap = k - 1`. So only `k ≤ 9` is reachable at n = 6, and the existence half still needs a
  `k`-gate circuit from a SAT model.
- **Gate elimination** (`elim2`) does not rescue a large optimum: it gives `LB = 2 + min(m0, m1)` from the
  two `(n-1)`-input restrictions, so it is bounded by the *smaller* restriction's minimum.

## The two units this settled tonight

- `L-meta-79040` (table `18369895817296935592`, 132 points). `s = 7` and `s = 8` are UNSAT on the
  authoritative `enc2` mirror, and kissat404 proves `s = 9` UNSAT in 374 s, so the optimum is **≥ 10**
  (the desk's stated bound was 8). The certificate for `cap = 9` is 12,507 states / 1.97 MB, and the
  gate-elimination bound is `2 + min(min0, min1)` maximised over the six inputs at `LB = 8` (measured:
  `P=0..5` give `min(min0,min1) = 6, 6, 4, 3, 6, 5`). With the optimum at 10, the value statement needs
  the 2 MB certificate, so it was handed back as `missing_lemma`.
- `L-meta-48430` was handed back the same way *before* this engine was found; its shape is the ∀∃ form
  above, so it was closable and was not closed. That is the concrete lesson: check for a
  merged framework `grep -l rootOK` in `Outside/` before rating a lower-bound unit out of reach.

## Rebuilding the two halves

```
# a general lower bound of cap+1 gates for a six-input table
python3 $PNP_SCRATCH/tools/runcert.py 6 <TT> <cap> - cert.json          # or SYMGENS='1,0,2,3,4,5;...'
python3 $PNP_SCRATCH/tools/emit2.py <MOD> '<TT>' 'and:0,1;or:6,2;...' <outwire> out.lean direct cert.json

# the exact size, and a CEGAR shortcut
python3 $PNP_SCRATCH/tools/exactsize.py 6 <TT> mono 12 300
python3 $PNP_SCRATCH/tools/cegar.py 6 9 <TT>
```

`emit2.py` asserts `len(gates) <= LB`; the emitted final theorem is the ∀∃ statement, and a value unit
needs its last block replaced by the `∧` form with `def C : Circuit := ⟨[...], outwire⟩` plus the same
`lb` (this is the shape of the merged `V_meta_*__k4`…`__k6` files, where `lb` comes from `LinkN2` LRAT
instead of the frontier).
