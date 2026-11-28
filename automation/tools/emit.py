#!/usr/bin/env python3
"""Write the Lean proof file for a statement of the shape
  forall s, HasCircuitSize 6 (fun x => Nat.testBit (TTEXPR) (sum ...)) s -> exists C, Monotone2 C /\ C.size <= s /\ forall x, C.eval (List.ofFn x) = ...
Usage: emit.py cert.json MODULE TTEXPR CIRCUIT OUTPUT out.lean [chunk]
  MODULE : e.g. L_meta_12321 ; TTEXPR: the exact table expression of the statement (Lean syntax)
  CIRCUIT: monotone witness gates 'and:0,1;or:6,2;...' (wire numbering: inputs 0..5, gate j = 6+j)
  OUTPUT : output wire.  Needs framework.lean and hdr.lean next to this script."""
import sys, json, os
here = os.path.dirname(os.path.abspath(__file__))
cj, mod, ttexpr, circ, outw, outf = sys.argv[1:7]
chunk = int(sys.argv[7]) if len(sys.argv) > 7 else 100
C = json.load(open(cj)); n = C['n']; cap = C['cap']; lb = cap + 1
gates = [g.split(':') for g in circ.split(';')]
assert len(gates) <= lb, 'witness larger than the bound'
ns = f'PEqualNP.Outside.{mod}_aux'
fw = open(os.path.join(here, 'framework_bt.lean')).read()
hdr = open(os.path.join(here, 'hdr.lean')).read().replace('PEqualNP.Outside.L_meta_12321_aux', ns)
keys = [tuple(k) for k, h in C['T']]
hints = {tuple(k): h for k, h in C['T']}
def L(l): return '[' + ','.join(map(str, l)) + ']'
def bt(lo, hi):
    if lo >= hi: return 'Tree.nil'
    mid = (lo + hi) // 2
    return f'(Tree.node {L(keys[mid])} {bt(lo, mid)} {bt(mid + 1, hi)})'
o = [hdr, fw, '']
o.append(f'def idx6 (x : Fin 6 → Bool) : ℕ :=\n  (if x 0 then 2 ^ 0 else 0) + (if x 1 then 2 ^ 1 else 0) + (if x 2 then 2 ^ 2 else 0) +\n    (if x 3 then 2 ^ 3 else 0) + (if x 4 then 2 ^ 4 else 0) + (if x 5 then 2 ^ 5 else 0)\n')
o.append('theorem sum_eq6 (x : Fin 6 → Bool) : (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = idx6 x := by\n  rw [Fin.sum_univ_six]; rfl\n')
o.append(f'def L_ : List ℕ := {L(range(1 << n))}')
o.append(f'def M_ : ℕ := {C["m"]}')
o.append(f'def Y_ : ℕ := {C["y"]}')
o.append(f'def XS_ : List ℕ := {L(C["xs"])}')
o.append('def PD_ : List (ℕ × ℕ) := [' + ','.join(f'({d},{r})' for d, r in C['pD']) + ']')
o.append('def PM_ : List (ℕ × ℕ) := [' + ','.join(f'({d},{r})' for d, r in C['pM']) + ']')
o.append('def G_ : List (List ℕ) := [' + ','.join(L(p) for p in C['G']) + ']')
o.append(f'noncomputable def T_cert : BT := {bt(0, len(keys))}')
chunks = [keys[i:i + chunk] for i in range(0, len(keys), chunk)]
for i, ch in enumerate(chunks):
    items = ','.join('(' + L(k) + ',[' + ','.join(f'({a},{b})' for a, b in hints[k]) + '])' for k in ch)
    o.append(f'noncomputable def K_{i} : List (List ℕ × List (ℕ × ℕ)) := [{items}]')
for i in range(len(chunks)):
    o.append(f'theorem c_{i} : K_{i}.all (fun kh => stepOK M_ Y_ PD_ PM_ G_ T_cert kh.1 kh.2) = true := by decide +kernel')
allK = ' ++ '.join(f'K_{i}' for i in range(len(chunks)))
def app(i):
    e = 'c_0'
    for k in range(1, len(chunks)): e = f'(all_app {e} c_{k})'
    return e
o.append('set_option maxRecDepth 100000 in')
o.append(f'theorem hK_cert : btToList T_cert = ({allK}).map Prod.fst := by decide +kernel')
o.append('set_option maxRecDepth 100000 in')
o.append(f'theorem hT_cert : ∀ x, btMem T_cert x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ G_ T_cert) x h = true :=\n  cover (p := stepOK M_ Y_ PD_ PM_ G_ T_cert) T_cert _ hK_cert {app(0)}')
o.append('set_option maxRecDepth 100000 in')
o.append(f'theorem lb : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit ({ttexpr}) (idx6 x)) s → {lb} ≤ s :=\n  lb_cert _ L_ M_ Y_ XS_ PD_ PM_ G_ T_cert {cap} {lb} rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)')
gl = ', '.join(f'⟨.{op}, [{ins}]⟩' for op, ins in gates)
stmt = (f'∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit ({ttexpr}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit ({ttexpr}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)')
o.append('set_option maxRecDepth 100000 in')
o.append(f'theorem main : {stmt} := by\n  intro s h\n  simp only [sum_eq6] at h ⊢\n  exact ⟨⟨[{gl}], {outw}⟩, by simp [PEqualNP.MetaComplexity.Monotone2], le_trans (by decide) (lb s h), by decide +kernel⟩')
o.append(f'\nend {ns}\n')
o.append(f'open {ns} in\ntheorem PEqualNP.Outside.{mod} : ({stmt}) :=\n  main\n')
txt = '\n'.join(o)
open(outf, 'w').write(txt)
print('bytes', len(txt.encode()), 'states', len(keys), 'chunks', len(chunks))
