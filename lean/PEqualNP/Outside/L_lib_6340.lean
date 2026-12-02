import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6340


set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def T : Nat := (650169491 : Nat) + (4242701228 : Nat) * 4294967296

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def fl : List Nat := [1, 4, 22, 34, 40, 43, 46, 49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def hl : List Nat := [7, 10, 15, 25, 26, 29, 37, 39, 58, 61, 63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wff : List Nat := [1, 5, 2, 2, 8, 3, 2, 17, 5, 4, 6, 2, 8, 2, 6, 5, 2, 6, 22, 2, 2, 2, 6, 16, 2, 2, 2, 34, 32, 42, 38, 32, 8, 8, 2, 32, 40, 42, 42, 32, 3, 2, 2, 42, 42, 43, 42, 33, 2, 6, 6, 38, 42, 42, 46, 32, 17, 5, 16, 32, 32, 33, 32, 49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def wfh : List Nat := [3, 2, 3, 9, 2, 5, 5, 3, 2, 5, 3, 5, 2, 5, 5, 2, 5, 5, 5, 2, 5, 5, 6, 2, 6, 16, 18, 20, 5, 6, 18, 20, 30, 2, 2, 2, 2, 2, 2, 32, 38, 42, 32, 38, 2, 8, 8, 8, 8, 8, 32, 32, 42, 56, 42, 3, 42, 47, 9, 27, 9, 33, 47, 42, 47, 47, 6, 42, 47, 8, 30, 12, 36, 38, 42, 47, 47, 3, 2, 3, 17, 16, 17, 33, 33, 48, 57, 51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def whhh : List Nat := [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 2, 7, 3, 2, 5, 5, 47, 2, 5, 31, 7, 2, 3, 7, 2, 3, 3, 3, 2, 3, 3, 7, 2, 2, 2, 7, 2, 2, 2, 2, 2, 2, 7, 2, 5, 3, 2, 7, 5, 5, 2, 5, 5, 7, 2, 5, 3, 2, 5, 7, 5, 2, 5, 5, 7, 2, 47, 3, 2, 5, 5, 7, 2, 5, 31, 7, 2, 2, 2, 2, 2, 2, 2, 7, 2, 2, 7, 2, 5, 3, 2, 5, 5, 5, 2, 7, 5, 7, 2, 31, 3, 2, 5, 5, 31, 2, 5, 7, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 2, 10, 10, 8, 27, 8, 2, 2, 27, 8, 27, 2, 10, 8, 10, 8, 8, 2, 2, 8, 8, 8, 2, 10, 27, 8, 10, 8, 2, 2, 42, 8, 27, 2, 10, 8, 8, 8, 10, 2, 2, 8, 8, 8, 2, 10, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 2, 10, 2, 2, 2, 2, 10, 27, 8, 42, 8, 2, 2, 10, 8, 27, 2, 10, 8, 8, 8, 8, 2, 2, 8, 10, 8, 2, 10, 27, 8, 27, 8, 2, 2, 27, 8, 10, 15, 2, 15, 3, 2, 5, 5, 47, 2, 5, 31, 2, 15, 15, 8, 27, 8, 2, 2, 27, 8, 27, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 3, 8, 15, 15, 8, 9, 3, 3, 8, 9, 9, 2, 27, 15, 8, 15, 8, 2, 2, 27, 8, 27, 5, 8, 15, 9, 8, 15, 5, 5, 8, 13, 13, 5, 2, 15, 3, 2, 5, 15, 5, 2, 5, 5, 47, 2, 15, 3, 2, 5, 5, 15, 2, 5, 31, 2, 27, 15, 8, 27, 8, 2, 2, 15, 8, 27, 5, 8, 15, 9, 8, 13, 5, 5, 8, 15, 13, 31, 27, 15, 9, 27, 13, 5, 31, 27, 13, 15, 25, 2, 3, 25, 2, 3, 3, 3, 2, 3, 3, 2, 25, 8, 25, 8, 8, 2, 2, 8, 8, 8, 3, 8, 25, 25, 8, 9, 3, 3, 8, 9, 9, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 2, 8, 8, 25, 25, 24, 2, 2, 24, 24, 24, 3, 8, 9, 25, 24, 25, 5, 3, 24, 57, 27, 3, 2, 3, 25, 2, 5, 25, 3, 2, 5, 3, 3, 2, 3, 25, 2, 3, 3, 25, 2, 3, 3, 2, 8, 8, 25, 24, 24, 2, 2, 25, 24, 24, 3, 8, 9, 25, 24, 57, 5, 3, 24, 25, 27, 3, 8, 9, 25, 24, 27, 3, 3, 24, 27, 25, 26, 2, 2, 2, 26, 2, 2, 2, 2, 2, 2, 2, 26, 27, 8, 26, 8, 2, 2, 42, 8, 27, 2, 27, 26, 8, 26, 8, 2, 2, 27, 8, 27, 2, 8, 8, 26, 26, 24, 2, 2, 24, 24, 24, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 2, 8, 8, 24, 26, 26, 2, 2, 24, 24, 24, 2, 2, 2, 2, 26, 2, 26, 2, 2, 2, 2, 2, 2, 2, 2, 26, 2, 2, 26, 2, 2, 2, 2, 42, 27, 24, 26, 24, 2, 2, 26, 24, 27, 2, 8, 8, 24, 26, 24, 2, 2, 24, 26, 24, 2, 27, 27, 24, 26, 24, 2, 2, 27, 24, 26, 29, 2, 5, 3, 2, 29, 5, 5, 2, 5, 5, 2, 29, 8, 8, 8, 29, 2, 2, 8, 8, 8, 5, 8, 29, 9, 8, 29, 5, 5, 8, 13, 13, 3, 8, 9, 29, 24, 29, 5, 3, 24, 57, 27, 2, 8, 8, 24, 29, 29, 2, 2, 24, 24, 24, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 5, 2, 5, 5, 2, 29, 29, 5, 2, 5, 5, 5, 2, 5, 3, 2, 29, 5, 29, 2, 5, 5, 2, 8, 8, 24, 24, 29, 2, 2, 29, 24, 24, 5, 8, 13, 57, 24, 29, 5, 5, 24, 29, 31, 5, 8, 13, 27, 24, 29, 5, 5, 24, 31, 29, 37, 2, 5, 3, 2, 5, 37, 5, 2, 5, 5, 2, 37, 2, 2, 2, 2, 37, 2, 2, 2, 2, 5, 2, 37, 3, 2, 5, 37, 5, 2, 5, 5, 3, 2, 3, 37, 2, 5, 37, 3, 2, 5, 3, 2, 2, 2, 2, 37, 2, 37, 2, 2, 2, 2, 5, 2, 5, 5, 2, 37, 37, 5, 2, 5, 5, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 5, 2, 5, 3, 2, 5, 37, 37, 32, 47, 47, 2, 2, 2, 2, 2, 2, 37, 32, 37, 32, 32, 5, 2, 5, 5, 2, 5, 37, 47, 32, 37, 47, 5, 2, 5, 3, 2, 5, 37, 47, 32, 47, 37, 39, 2, 47, 3, 2, 5, 5, 39, 2, 5, 31, 2, 39, 2, 2, 2, 2, 2, 39, 2, 2, 2, 47, 2, 39, 3, 2, 5, 5, 39, 2, 5, 31, 3, 2, 3, 39, 2, 3, 3, 39, 2, 3, 3, 2, 2, 2, 2, 39, 2, 2, 39, 2, 2, 2, 5, 2, 5, 3, 2, 39, 5, 39, 2, 5, 5, 5, 2, 5, 3, 2, 5, 39, 39, 32, 47, 47, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 2, 2, 2, 2, 2, 2, 32, 39, 39, 32, 38, 5, 2, 5, 3, 2, 5, 47, 39, 32, 39, 47, 31, 2, 31, 3, 2, 5, 47, 39, 38, 47, 39, 58, 2, 2, 2, 2, 2, 2, 2, 58, 2, 2, 2, 58, 27, 8, 42, 8, 2, 2, 58, 8, 27, 2, 27, 58, 8, 27, 8, 2, 2, 58, 8, 27, 2, 8, 8, 58, 24, 24, 2, 2, 58, 24, 24, 2, 42, 27, 24, 58, 24, 2, 2, 58, 24, 27, 2, 8, 8, 24, 24, 58, 2, 2, 58, 24, 24, 2, 2, 2, 2, 2, 2, 58, 32, 58, 32, 32, 2, 2, 2, 2, 2, 2, 32, 58, 58, 32, 38, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 58, 2, 8, 8, 24, 24, 24, 32, 32, 58, 58, 56, 2, 27, 27, 24, 27, 24, 32, 38, 58, 56, 58, 61, 2, 5, 3, 2, 5, 5, 5, 2, 61, 5, 2, 61, 8, 8, 8, 8, 2, 2, 8, 61, 8, 5, 8, 61, 9, 8, 13, 5, 5, 8, 61, 13, 3, 8, 9, 61, 24, 57, 5, 3, 24, 61, 27, 2, 8, 8, 24, 61, 24, 2, 2, 24, 61, 24, 5, 8, 13, 57, 24, 61, 5, 5, 24, 61, 31, 5, 2, 5, 5, 2, 5, 61, 47, 32, 61, 47, 5, 2, 5, 3, 2, 5, 47, 61, 32, 61, 47, 2, 8, 8, 24, 24, 24, 32, 32, 61, 61, 56, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 5, 8, 13, 27, 24, 31, 47, 47, 56, 61, 61, 63, 2, 31, 3, 2, 5, 5, 31, 2, 5, 63, 2, 63, 27, 8, 27, 8, 2, 2, 27, 8, 63, 31, 27, 63, 9, 27, 13, 5, 31, 27, 13, 63, 3, 8, 9, 63, 24, 27, 3, 3, 24, 27, 63, 2, 27, 27, 24, 63, 24, 2, 2, 27, 24, 63, 5, 8, 13, 27, 24, 63, 5, 5, 24, 31, 63, 5, 2, 5, 3, 2, 5, 63, 47, 32, 47, 63, 31, 2, 31, 3, 2, 5, 47, 63, 38, 47, 63, 2, 27, 27, 24, 27, 24, 32, 38, 63, 56, 63, 5, 8, 13, 27, 24, 31, 47, 47, 56, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def F (j : Fin 8) : Fin 6 → Bool := fun i => Nat.testBit (fl.getD j 0) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def H (j : Fin 11) : Fin 6 → Bool := fun i => Nat.testBit (hl.getD j 0) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def WFF (j k : Fin 8) : Fin 6 → Bool := fun i => Nat.testBit (wff.getD (8 * j + k) 0) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def WFH (j : Fin 8) (k : Fin 11) : Fin 6 → Bool := fun i => Nat.testBit (wfh.getD (11 * j + k) 0) i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def WHHH (j k l : Fin 11) : Fin 6 → Bool :=
  fun i => Nat.testBit (whhh.getD (121 * j + 11 * k + l) 0) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def covers (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma code_eq (x : Fin 6 → Bool) : code x =
    (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
    (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
  simp [code, Fin.sum_univ_six]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma F_one : ∀ j : Fin 8, Nat.testBit T (code (F j)) = true := by
  intro j; simp only [code_eq]; revert j; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma H_one : ∀ j : Fin 11, Nat.testBit T (code (H j)) = true := by
  intro j; simp only [code_eq]; revert j; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma WFF_zero : ∀ j k : Fin 8, j ≠ k → Nat.testBit T (code (WFF j k)) = false := by
  intro j k; simp only [code_eq]; revert j k; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma WFH_zero : ∀ (j : Fin 8) (k : Fin 11), Nat.testBit T (code (WFH j k)) = false := by
  intro j k; simp only [code_eq]; revert j k; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma WHHH_zero : ∀ j k l : Fin 11, j ≠ k → j ≠ l → k ≠ l →
    Nat.testBit T (code (WHHH j k l)) = false := by
  intro j k l; simp only [code_eq]; revert k l; fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma WFF_agree : ∀ j k : Fin 8, ∀ i : Fin 6, F j i = F k i → WFF j k i = F j i := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma WFH_agree : ∀ (j : Fin 8) (k : Fin 11), ∀ i : Fin 6, F j i = H k i → WFH j k i = F j i := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma WHHH_agree : ∀ j k l : Fin 11, ∀ i : Fin 6, H j i = H k i → H k i = H l i →
    WHHH j k l i = H j i := by
  intro j; fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma val_eq (c : Fin 6 → Fin 3) (a b : Fin 6 → Bool) (i : Fin 6) (_h2 : c i ≠ 2)
    (ha : c i = (if a i then 1 else 0)) (hb : c i = (if b i then 1 else 0)) : a i = b i := by
  rw [ha] at hb
  cases ha' : a i <;> cases hb' : b i <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma covers_mid (c : Fin 6 → Fin 3) (a b w : Fin 6 → Bool)
    (hw : ∀ i, a i = b i → w i = a i) (ha : covers c a) (hb : covers c b) : covers c w := by
  intro i
  by_cases h2 : c i = 2
  · exact Or.inl h2
  · have hab : a i = b i := val_eq c a b i h2 ((ha i).resolve_left h2) ((hb i).resolve_left h2)
    rw [hw i hab]; exact ha i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma covers_mid3 (c : Fin 6 → Fin 3) (a b d w : Fin 6 → Bool)
    (hw : ∀ i, a i = b i → b i = d i → w i = a i)
    (ha : covers c a) (hb : covers c b) (hd : covers c d) : covers c w := by
  intro i
  by_cases h2 : c i = 2
  · exact Or.inl h2
  · have hab : a i = b i := val_eq c a b i h2 ((ha i).resolve_left h2) ((hb i).resolve_left h2)
    have hbd : b i = d i := val_eq c b d i h2 ((hb i).resolve_left h2) ((hd i).resolve_left h2)
    rw [hw i hab hbd]; exact ha i

end PEqualNP.Outside.L_lib_6340

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
open PEqualNP.Outside.L_lib_6340 in
theorem PEqualNP.Outside.L_lib_6340 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((650169491 : Nat) + (4242701228 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hst
  obtain ⟨cover, hcard, h⟩ := hst
  have h' : ∀ x, Nat.testBit T (PEqualNP.Outside.L_lib_6340.code x) = true ↔ ∃ cube ∈ cover, covers cube x := h
  have hz : ∀ c ∈ cover, ∀ x, covers c x → Nat.testBit T (PEqualNP.Outside.L_lib_6340.code x) = false → False := by
    intro c hc x hx h0
    have := (h' x).2 ⟨c, hc, hx⟩
    rw [h0] at this
    exact Bool.false_ne_true this
  have hexF : ∀ j : Fin 8, ∃ cube ∈ cover, covers cube (F j) := fun j => (h' (F j)).1 (F_one j)
  have hexH : ∀ j : Fin 11, ∃ cube ∈ cover, covers cube (H j) := fun j => (h' (H j)).1 (H_one j)
  choose g hg hgc using hexF
  choose f hf hfc using hexH
  have ginj : Function.Injective g := by
    intro j k hjk
    by_contra hne
    exact hz (g j) (hg j) _ (covers_mid (g j) (F j) (F k) (WFF j k) (WFF_agree j k) (hgc j)
      (hjk ▸ hgc k)) (WFF_zero j k hne)
  have gf : ∀ j k, g j ≠ f k := by
    intro j k hjk
    exact hz (g j) (hg j) _ (covers_mid (g j) (F j) (H k) (WFH j k) (WFH_agree j k) (hgc j)
      (hjk ▸ hfc k)) (WFH_zero j k)
  set G := (Finset.univ : Finset (Fin 8)).image g
  set S := (Finset.univ : Finset (Fin 11)).image f
  have hG : G.card = 8 := by
    rw [Finset.card_image_of_injective _ ginj]; simp
  have hdisj : Disjoint G S := by
    rw [Finset.disjoint_left]
    intro c hcG hcS
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hcG
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hcS
    exact gf j k hk.symm
  have hsub : G ∪ S ⊆ cover := by
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc; exact hg j
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc; exact hf j
  have hfib : ∀ c ∈ S, ((Finset.univ : Finset (Fin 11)).filter fun x => f x = c).card ≤ 2 := by
    intro c hcS
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.1 hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
    subst ha
    exact hz (f a) (hf a) _ (covers_mid3 (f a) (H a) (H b) (H d) (WHHH a b d) (WHHH_agree a b d)
      (hfc a) (hb ▸ hfc b) (hd ▸ hfc d)) (WHHH_zero a b d hab had hbd)
  have hS : 11 ≤ 2 * S.card := by
    have := Finset.card_le_mul_card_image (f := f) (Finset.univ : Finset (Fin 11)) 2 hfib
    simpa using this
  have hu := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hu
  omega
