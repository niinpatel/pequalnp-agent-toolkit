#!/usr/bin/env python3
"""Lean file writer with a gate-elimination TREE for the lower bound (generalises emit2.py).
Usage: emit3.py spec.json out.lean
spec: {"mod": "L_meta_123", "ttexpr": "A * 2 ^ 32 + B", "circ": "and:0,1;or:6,2;...", "outw": 15,
       "tree": NODE}
NODE: {"kind": "cert", "file": cert.json}                       (runcert.py, rows 0..63; LB = cap + 1)
    | {"kind": "one", "p": P, "b": 0|1, "dep": ROW, "child": NODE}   (one_gate_at: LB = 1 + LB(child))
    | {"kind": "two", "p": P, "dep": ROW, "c0": NODE, "c1": NODE}    (gate_elim_at: LB = 2 + min)
A child's function is the parent's with input P fixed to b (Function.update, innermost first).
DEP is a row where flipping input P changes the node's function.  Env CHUNK (default 10)."""
import sys, json, os
here = os.path.dirname(os.path.abspath(__file__))
spec = json.load(open(sys.argv[1])); outf = sys.argv[2]
mod, ttexpr, circ, outw = spec['mod'], spec['ttexpr'], spec['circ'], spec['outw']
chunk = int(os.environ.get('CHUNK', '10'))
ns = f'PEqualNP.Outside.{mod}_aux'
fw = open(os.path.join(here, 'framework_bt.lean')).read()
hdr = open(os.path.join(here, 'hdr.lean')).read().replace('PEqualNP.Outside.L_meta_12321_aux', ns)
def L(l): return '[' + ','.join(map(str, l)) + ']'
FX = f'Nat.testBit ({ttexpr})'
def block(C, P, fbody, lbname):
    keys = [tuple(k) for k, h in C['T']]; hints = {tuple(k): h for k, h in C['T']}
    cap = C['cap']; lb = cap + 1
    def bt(lo, hi):
        if lo >= hi: return 'Tree.nil'
        mid = (lo + hi) // 2
        return f'(Tree.node {L(keys[mid])} {bt(lo, mid)} {bt(mid + 1, hi)})'
    o = []
    rows = C.get('rows', list(range(64))); LR = 'L_'
    if rows != list(range(64)):
        LR = f'{P}L'; o.append(f'def {P}L : List ℕ := {L(rows)}')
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
    o.append(f'theorem {lbname} : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => {fbody}) s → {lb} ≤ s :=\n  lb_cert _ {LR} {P}M {P}Y {P}XS {P}PD {P}PM {P}G {P}T {cap} {lb} rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨fun _ => false, fun _ => true, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) {P}hT (by decide +kernel)')
    return o, lb
def U(path):
    s = 'x'
    for p, b in reversed(path): s = f'(Function.update {s} {p} {"true" if b else "false"})'
    return s
o = [hdr, fw, '']
o.append('def idx6 (x : Fin 6 → Bool) : ℕ :=\n  (if x 0 then 2 ^ 0 else 0) + (if x 1 then 2 ^ 1 else 0) + (if x 2 then 2 ^ 2 else 0) +\n    (if x 3 then 2 ^ 3 else 0) + (if x 4 then 2 ^ 4 else 0) + (if x 5 then 2 ^ 5 else 0)\n')
o.append('theorem sum_eq6 (x : Fin 6 → Bool) : (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = idx6 x := by\n  rw [Fin.sum_univ_six]; rfl\n')
o.append(f'def L_ : List ℕ := {L(range(64))}')
cnt = [0]
def emit(node, path, name):
    """emits lemmas for node (children first); returns its lower bound"""
    fb = f'{FX} (idx6 {U(path)})'
    F = f'(fun x : Fin 6 → Bool => {fb})'
    k = node['kind']
    if k == 'cert':
        C = json.load(open(node['file'])); cnt[0] += 1
        lines, lb = block(C, f'z{cnt[0]}', fb, name); o.extend(lines); return lb
    p = node['p']; dep = node['dep']
    if k == 'one':
        b = node['b']; bl = 'true' if b else 'false'
        lc = emit(node['child'], path + [(p, b)], name + 'o'); lb = lc + 1
        o.append('set_option maxRecDepth 100000 in')
        o.append(f'theorem {name} : ∀ s : ℕ, HasCircuitSize 6 {F} s → {lb} ≤ s := by\n  intro s h\n  obtain ⟨s2, hs, h2⟩ := one_gate_at 5 {F} {p} {bl} s\n    ⟨fun i => Nat.testBit {dep} i, by decide +kernel⟩ ⟨fun _ => false, fun _ => true, by decide +kernel⟩ h\n  have := {name}o s2 h2; omega')
        return lb
    l0 = emit(node['c0'], path + [(p, 0)], name + 'f'); l1 = emit(node['c1'], path + [(p, 1)], name + 't')
    lb = 2 + min(l0, l1)
    o.append('set_option maxRecDepth 100000 in')
    o.append(f'theorem {name} : ∀ s : ℕ, HasCircuitSize 6 {F} s → {lb} ≤ s := by\n  intro s h\n  obtain ⟨b, s2, hs, h2⟩ := gate_elim_at 5 {F} {p} s\n    ⟨fun i => Nat.testBit {dep} i, by decide +kernel⟩\n    (fun b => by cases b <;> exact ⟨fun _ => false, fun _ => true, by decide +kernel⟩) h\n  cases b\n  · have := {name}f s2 h2; omega\n  · have := {name}t s2 h2; omega')
    return lb
LB = emit(spec['tree'], [], 'lb')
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
