-- Accepted shape for a "side table" existence unit: an explicit circuit gate list, then
-- `decide` for ReadsBack / size / Represents and one `rcases ... <;> simp` case split per
-- monotonicity obligation.  Copied verbatim from $PNP_CLONE/lean/PEqualNP/Outside/L_meta_63792.lean.
--
-- L-meta-63792, 5x5 table 16235683, Monotone2, size <= 11, ReadsBack 10: the posted bound is met
-- exactly.  localcheck.sh ACCEPTED (axioms [propext]); merged upstream in PR #68315 on 2026-11-29.
-- The gate list was produced by analysis/side-five-six-tables/witness.py, which recomputes this
-- same 11-gate circuit byte for byte.
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63792

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem fan : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  decide

theorem sz : C.size ≤ 11 := by
  decide

theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235683 (5 * i.val + j.val)) C := by
  decide

end PEqualNP.Outside.L_meta_63792

theorem PEqualNP.Outside.L_meta_63792 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235683 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63792.C, PEqualNP.Outside.L_meta_63792.fan, PEqualNP.Outside.L_meta_63792.back, PEqualNP.Outside.L_meta_63792.sz, PEqualNP.Outside.L_meta_63792.rep⟩
