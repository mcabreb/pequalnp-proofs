import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72911 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609957 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [13, 17]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [1, 18]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [19, 22]⟩], 23⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
