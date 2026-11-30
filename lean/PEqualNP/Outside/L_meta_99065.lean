import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99065 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (366537561943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446718409814616232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 9]⟩, ⟨.not, [13]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [16, 15]⟩], 18⟩, ?_, by decide, ?_, 18, 17, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hk a ha
    have hlen : k < 13 := by
      by_contra h
      push_neg at h
      rw [List.getElem?_eq_none (by simpa using h)] at hk
      simp at hk
    interval_cases k <;> simp at hk <;> subst hk <;> simp at ha <;> omega
