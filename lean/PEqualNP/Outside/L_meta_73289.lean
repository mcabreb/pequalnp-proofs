import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_73289 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622442 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.and, [6, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [19, 5]⟩, ⟨.or, [21, 20]⟩, ⟨.and, [18, 23]⟩, ⟨.and, [0, 22]⟩, ⟨.or, [25, 24]⟩, ⟨.and, [17, 4]⟩, ⟨.not, [26]⟩], 28⟩, ?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
