import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70180 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768992 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [18, 17]⟩], 19⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
