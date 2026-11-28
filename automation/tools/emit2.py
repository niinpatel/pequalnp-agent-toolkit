#!/usr/bin/env python3
"""Lean file writer, general form.  Proves
  forall s, HasCircuitSize 6 (fun x => Nat.testBit (TTEXPR) (sum ...)) s -> exists monotone C of size <= s ...
from a lower bound LB on AND/OR/NOT circuits (s >= LB) and a monotone witness with <= LB gates.
Usage:
  emit2.py MODULE TTEXPR CIRCUIT OUTWIRE out.lean direct cert.json
  emit2.py MODULE TTEXPR CIRCUIT OUTWIRE out.lean elim2 P DEPROW cert_b0.json cert_b1.json
    elim2: gate_elim_at on input P (both restrictions certified; LB = 2 + min(cap0, cap1) + 1),
    DEPROW: a row r where flipping input P changes f.
  CIRCUIT: 'and:0,1;or:6,2;...'  (inputs 0..5, gate j is wire 6+j).  Env CHUNK (default 10).
Certificates come from runcert.py (rows 0..63)."""
import sys, json, os
here = os.path.dirname(os.path.abspath(__file__))
mod, ttexpr, circ, outw, outf, mode = sys.argv[1:7]
rest = sys.argv[7:]
chunk = int(os.environ.get('CHUNK', '10'))
ns = f'PEqualNP.Outside.{mod}_aux'
fw = open(os.path.join(here, 'framework_bt.lean')).read()
hdr = open(os.path.join(here, 'hdr.lean')).read().replace('PEqualNP.Outside.L_meta_12321_aux', ns)
def L(l): return '[' + ','.join(map(str, l)) + ']'
FX = f'Nat.testBit ({ttexpr})'
def block(C, P, fbody, lbname):
    """fbody: Lean expression in x for the function; returns lines and lower bound value"""
    keys = [tuple(k) for k, h in C['T']]; hints = {tuple(k): h for k, h in C['T']}
    cap = C['cap']; lb = cap + 1
    def bt(lo, hi):
        if lo >= hi: return 'Tree.nil'
        mid = (lo + hi) // 2
        return f'(Tree.node {L(keys[mid])} {bt(lo, mid)} {bt(mid + 1, hi)})'
    o = []
    o.append(f'def {P}M : ℕ := {C["m"]}')
    o.append(f'def {P}Y : ℕ := {C["y"]}')
    o.append(f'def {P}XS : List ℕ := {L(C["xs"])}')
    o.append(f'def {P}PD : List (ℕ × ℕ) := [' + ','.join(f'({d},{r})' for d, r in C['pD']) + ']')
    o.append(f'def {P}PM : List (ℕ × ℕ) := [' + ','.join(f'({d},{r})' for d, r in C['pM']) + ']')
    o.append(f'def {P}G : List (List ℕ) := [' + ','.join(L(p) for p in C['G']) + ']')
    o.append(f'noncomputable def {P}T : BT := {bt(0, len(keys))}')
    chunks = [keys[i:i + chunk] for i in range(0, len(keys), chunk)]
    for i, ch in enumerate(chunks):
        items = ','.join('(' + L(k) + ',[' + ','.join(f'({a},{b})' for a, b in hints[k]) + '])' for k in ch)
        o.append(f'noncomputable def {P}K{i} : List (List ℕ × List (ℕ × ℕ)) := [{items}]')
    S = f'stepOK {P}M {P}Y {P}PD {P}PM {P}G {P}T'
    for i in range(len(chunks)):
        o.append(f'theorem {P}c{i} : {P}K{i}.all (fun kh => {S} kh.1 kh.2) = true := by decide +kernel')
    allK = ' ++ '.join(f'{P}K{i}' for i in range(len(chunks)))
    e = f'{P}c0'
    for k in range(1, len(chunks)): e = f'(all_app {e} {P}c{k})'
    o.append('set_option maxRecDepth 100000 in')
    o.append(f'theorem {P}hK : btToList {P}T = ({allK}).map Prod.fst := by decide +kernel')
    o.append('set_option maxRecDepth 100000 in')
    o.append(f'theorem {P}hT : ∀ x, btMem {P}T x = true → ∃ h, ({S}) x h = true :=\n  cover (p := {S}) {P}T _ {P}hK {e}')
    o.append('set_option maxRecDepth 100000 in')
    o.append(f'theorem {lbname} : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => {fbody}) s → {lb} ≤ s :=\n  lb_cert _ L_ {P}M {P}Y {P}XS {P}PD {P}PM {P}G {P}T {cap} {lb} rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) {P}hT (by decide +kernel)')
    return o, lb
o = [hdr, fw, '']
o.append('def idx6 (x : Fin 6 → Bool) : ℕ :=\n  (if x 0 then 2 ^ 0 else 0) + (if x 1 then 2 ^ 1 else 0) + (if x 2 then 2 ^ 2 else 0) +\n    (if x 3 then 2 ^ 3 else 0) + (if x 4 then 2 ^ 4 else 0) + (if x 5 then 2 ^ 5 else 0)\n')
o.append('theorem sum_eq6 (x : Fin 6 → Bool) : (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = idx6 x := by\n  rw [Fin.sum_univ_six]; rfl\n')
o.append(f'def L_ : List ℕ := {L(range(64))}')
if mode == 'direct':
    C = json.load(open(rest[0]))
    lines, LB = block(C, 'a', f'{FX} (idx6 x)', 'lb')
    o += lines
else:
    P, dep, c0, c1 = int(rest[0]), int(rest[1]), json.load(open(rest[2])), json.load(open(rest[3]))
    l0, lb0 = block(c0, 'a', f'{FX} (idx6 (Function.update x {P} false))', 'lb0')
    l1, lb1 = block(c1, 'b', f'{FX} (idx6 (Function.update x {P} true))', 'lb1')
    o += l0 + l1
    LB = 2 + min(lb0, lb1)
    o.append('set_option maxRecDepth 100000 in')
    o.append(f'theorem lb : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => {FX} (idx6 x)) s → {LB} ≤ s := by\n  intro s h\n  obtain ⟨b, s2, hs, h2⟩ := gate_elim_at 5 (fun x : Fin 6 → Bool => {FX} (idx6 x)) {P} s\n    ⟨fun i => Nat.testBit {dep} i, by decide +kernel⟩\n    (fun b => by cases b <;> exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩) h\n  cases b\n  · have := lb0 s2 h2; omega\n  · have := lb1 s2 h2; omega')
gates = [g.split(':') for g in circ.split(';')]
assert len(gates) <= LB, 'witness larger than the bound'
gl = ', '.join(f'⟨.{op}, [{ins}]⟩' for op, ins in gates)
stmt = (f'∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit ({ttexpr}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit ({ttexpr}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)')
o.append('set_option maxRecDepth 100000 in')
o.append(f'theorem main : {stmt} := by\n  intro s h\n  simp only [sum_eq6] at h ⊢\n  exact ⟨⟨[{gl}], {outw}⟩, by simp [PEqualNP.MetaComplexity.Monotone2], le_trans (by decide) (lb s h), by decide +kernel⟩')
o.append(f'\nend {ns}\n')
o.append(f'open {ns} in\ntheorem PEqualNP.Outside.{mod} : ({stmt}) :=\n  main\n')
txt = '\n'.join(o)
open(outf, 'w').write(txt)
print('bytes', len(txt.encode()), 'LB', LB)
