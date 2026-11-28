#!/usr/bin/env python3
"""emit_rep.py <truth json> <module> <statement file> <out.lean> [not]
Lean file proving a posted witness statement from a truth.py SAT circuit:
  mono : PEqualNP.Represents.RepSizeAtMost (fun u v => ...) k          (template: merged L_meta_20357)
  not  : ∃ C : Circuit, FanInTwo C ∧ C.size ≤ k ∧ Represents (...) C   (same idea with a NOT-aware Bool check)
Padding gates (a prefix in gentt's normal form) are dropped and wire numbers shifted."""
import sys, json
w = json.load(open(sys.argv[1])); mod = sys.argv[2]; stmt = open(sys.argv[3]).read().strip(); out = sys.argv[4]
NOT = len(sys.argv) > 5 and sys.argv[5] == 'not'
n = w['n']; gates = w['gates']
pads = [j for j, g in enumerate(gates) if 2 in g[0]]
p = len(pads); assert pads == list(range(p)), 'padding is not a prefix'
sh = lambda k: k if k < n else k - p
gs = []
for op, a, b in gates[p:]:
    if 3 in op: gs.append(f'⟨.not, [{sh(a[0])}]⟩')
    elif 0 in op: gs.append(f'⟨.and, [{sh(a[0])}, {sh(b[0])}]⟩')
    else: gs.append(f'⟨.or, [{sh(a[0])}, {sh(b[0])}]⟩')
o = w['out'][0]; assert o < n + len(gates), 'output wire missing'
full = f'PEqualNP.Outside.{mod}'; ns = full + '_aux'
okops = '| GateOp.and => true | GateOp.or => true' + (' | GateOp.not => true' if NOT else '')
pred = 'PEqualNP.MetaComplexity.FanInTwo' if NOT else 'Monotone2'
body = (f'⟨C_, twoB_sound C_ (by decide +kernel), by decide, by decide +kernel⟩')
src = f'''import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[{', '.join(gs)}], {sh(o)}⟩

def twoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with {okops} | _ => false) &&
    Nat.ble g.inputs.length 2

theorem twoB_sound (C : Circuit) (h : twoB C = true) : {pred} C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : {stmt} :=
  {body}

end {ns}

theorem {full} : {stmt} :=
  {ns}.main
'''
open(out, 'w').write(src)
print(f'{out}: {len(gs)} gates, output wire {sh(o)}')
