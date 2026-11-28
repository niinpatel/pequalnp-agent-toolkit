#!/usr/bin/env python3
"""nemit.py <probe json> <out.lean> [statement]: Lean file for a NOT-gate witness (families A and B of nprobe.py).
Statement taken from cache/gaps.json unless given (for tests). GateOp has no DecidableEq, so the conjuncts that
compare an operation with NOT are proved by explicit terms (a Bool test isNot, decided, then converted)."""
import sys, json
import os, sys; sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), d) for d in ('.', '../tools', '../automation/tools', '../../automation/tools')]
from pnp_config import RUN as P
w = json.load(open(sys.argv[1])); gid = w['gid']; mod = gid.replace('-', '_'); n = w['n']
stmt = sys.argv[3] if len(sys.argv) > 3 else {g['id']: g for g in json.load(open(P + '/cache/gaps.json'))['gaps']}[gid]['statement']
OP = {'and': 'GateOp.and', 'or': 'GateOp.or', 'not': 'GateOp.not'}
gl = ', '.join(f'⟨{OP[op]}, [{", ".join(map(str, ins))}]⟩' for op, ins in w['gates'])
jn = [j for j, (op, ins) in enumerate(w['gates']) if op == 'not' and (w['fam'] == 'A' or ins[0] >= n)][0]
an = w['gates'][jn][1][0]
mem = 'List.Mem.tail _ (' * jn + 'List.Mem.head _' + ')' * jn
NS = f'PEqualNP.Outside.{mod}'
if w['fam'] == 'A':
    desc = 'a fan-in-two circuit with a one-input NOT gate'
    extra = f'''
lemma someNot : ∃ g ∈ circ.gates, g.op = GateOp.not ∧ g.inputs.length = 1 :=
  ⟨⟨GateOp.not, [{an}]⟩, {mem}, rfl, rfl⟩
'''
    conj = f'{NS}.someNot, ?_, ?_'
else:
    desc = ('AND/OR/NOT gates of fan-in at most two, each reading earlier wires, none dead, no NOT reading a NOT, '
            'some NOT reading a gate')
    extra = f'''
lemma nn : ∀ g ∈ circ.gates, isNot g.op = true → {n} ≤ g.inputs.headD 0 →
    isNot (circ.gates.getD (g.inputs.headD 0 - {n}) ⟨GateOp.and, []⟩).op = false := by
  decide

lemma nn' : ∀ g ∈ circ.gates, g.op = GateOp.not → {n} ≤ g.inputs.headD 0 →
    (circ.gates.getD (g.inputs.headD 0 - {n}) ⟨GateOp.and, []⟩).op ≠ GateOp.not := by
  intro g hg h1 h2 h3
  have h4 := nn g hg ((isNot_iff _).1 h1) h2
  rw [(isNot_iff _).1 h3] at h4
  cases h4

lemma someNot : ∃ g ∈ circ.gates, g.op = GateOp.not ∧ {n} ≤ g.inputs.headD 0 :=
  ⟨⟨GateOp.not, [{an}]⟩, {mem}, rfl, by decide⟩
'''
    conj = f"?_, ?_, ?_, ?_, {NS}.nn', {NS}.someNot"
simpl = '' if w['fam'] == 'A' else '\n    (try simp only [PEqualNP.MetaComplexity.NestedCover.ReadsBack, PEqualNP.MetaComplexity.NestedCover.gateAt]) <;>'
src = f'''import Mathlib
import PEqualNP.Defs

-- A circuit of {len(w['gates'])} gates ({desc}) for the function with truth table {w['tt']} on {n} inputs,
-- found by a SAT search. The remaining properties, including the value on all {2 ** n} inputs, are checked by `decide`.

namespace {NS}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit := ⟨[{gl}], {w['out']}⟩

def okOp : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

lemma okOp_mem (o : GateOp) (h : okOp o = true) :
    o ∈ ({{GateOp.and, GateOp.or, GateOp.not}} : Set GateOp) := by
  cases o <;> simp_all [okOp]

lemma all_ok : ∀ g ∈ circ.gates, okOp g.op = true ∧ g.inputs.length ≤ 2 := by
  decide

lemma fan : FanInTwo circ := fun g hg => ⟨okOp_mem _ (all_ok g hg).1, (all_ok g hg).2⟩

def isNot : GateOp → Bool
  | GateOp.not => true
  | _ => false

lemma isNot_iff (o : GateOp) : o = GateOp.not ↔ isNot o = true := by
  cases o <;> simp [isNot]
{extra}
end {NS}

theorem {NS} : ({stmt}) := by
  refine ⟨{NS}.circ, {NS}.fan, {conj}⟩ <;>{simpl}
    decide
'''
open(sys.argv[2], 'w').write(src)
print('wrote', sys.argv[2], len(w['gates']), 'gates')
