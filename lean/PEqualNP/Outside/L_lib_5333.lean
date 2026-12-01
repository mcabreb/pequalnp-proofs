import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5333 : (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1481185081 : Nat) + (1978678929 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro code
  refine ⟨{![1, 1, 0, 0, 2, 0], ![2, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 2, 0], ![0, 1, 1, 2, 1, 2],
    ![1, 1, 0, 2, 1, 0], ![0, 0, 2, 0, 0, 2], ![1, 1, 1, 0, 2, 1], ![0, 2, 2, 1, 1, 1],
    ![1, 0, 0, 1, 0, 2], ![0, 2, 0, 1, 0, 0], ![2, 1, 0, 1, 0, 1], ![1, 0, 2, 1, 0, 1],
    ![2, 0, 1, 2, 1, 1], ![0, 0, 1, 1, 2, 2]}, by decide, ?_⟩
  have hc : ∀ x : Fin 6 → Bool, code x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    intro x; simp [code, Fin.sum_univ_six]
  intro x
  rw [hc x]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  revert x
  decide
