#!/usr/bin/env python3
"""side5emit.py T G MODEL OUT.lean -- write the `L-meta-72535`-shaped witness from a decoded model.

The statement is
  ∃ C, Monotone2 C ∧ ReadsBack 10 C ∧ C.size ≤ 9 ∧ Represents (fun i j => Nat.testBit T (5*i+j)) C
and every obligation is decidable, so the proof is the circuit plus four `decide`s. The circuit is
replayed here on the 25 one-hot inputs first; nothing is written unless that replay has 0 mismatches.
"""
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from side5sat import decode, replay, rows_of

def lean_gates(gates):
    return ', '.join(f'⟨.{op}, [{s[0]},{s[1]}]⟩' for op, s in gates)

if __name__ == '__main__':
    T, G, model, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    mtxt = open(model).read()
    model_lits = [int(t) for t in mtxt.split() if t.lstrip('-').isdigit()]
    gates = decode(T, G, model_lits)
    if any(s[0] is None or s[1] is None for _, s in gates):
        sys.exit('model does not select two sources for every gate')
    ow = 10 + G - 1
    bad = replay(T, gates, ow)
    print(f'gates={G} out={ow} row_mismatches={bad}')
    if bad:
        sys.exit('replay disagrees with the table; not writing')
    txt = f'''import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72535_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The circuit: inputs 0-4 are the row bits, 5-9 the column bits; gate j is wire 10 + j. -/
def C : Circuit := ⟨[{lean_gates(gates)}], {ow}⟩

end PEqualNP.Outside.L_meta_72535_aux

open PEqualNP.Outside.L_meta_72535_aux in
theorem PEqualNP.Outside.L_meta_72535 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ {G} ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit {T} (5 * i.val + j.val)) C) := by
  refine ⟨C, by simp [PEqualNP.MetaComplexity.Monotone2, C], ?_, by decide +kernel, by decide +kernel⟩
  decide +kernel
'''
    open(out, 'w').write(txt)
    print('wrote', out, len(txt), 'bytes')
