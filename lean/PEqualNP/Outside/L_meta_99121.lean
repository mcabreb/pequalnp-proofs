import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99121 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4222532723898239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18442521403479591040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.not, [14]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [16]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 19⟩, ?_, by decide, ?_, 19, 18, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hk a ha
    have hlen : k < 14 := by
      by_contra h
      push_neg at h
      rw [List.getElem?_eq_none (by simpa using h)] at hk
      simp at hk
    interval_cases k <;> simp at hk <;> subst hk <;> simp at ha <;> omega
