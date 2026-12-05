import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25391_aux

open PEqualNP.UniformTemplate

theorem dig_shift (n p C Q v b a : ℕ) (hn : 0 < n) (hp : p = n ^ (a - 1)) (hC : C < p) (hv : v < n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dig n (C + p * (n * Q + v)) b = if b = a then v else
      (if b < a then C / n ^ (b - 1) % n else Q / n ^ (b - 1 - a) % n) := by
  have hp0 : 0 < p := hp ▸ Nat.pow_pos hn
  unfold dig
  split_ifs with h1 h2
  · subst h1
    rw [← hp, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hC, zero_add, Nat.add_comm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · have he : p = n ^ (b - 1) * (n * n ^ (a - b - 1)) := by
      rw [hp, ← pow_succ', ← pow_add]; congr 1; omega
    have : C + p * (n * Q + v) = C + n ^ (b - 1) * (n * (n ^ (a - b - 1) * (n * Q + v))) := by
      rw [he]; ring
    rw [this, Nat.add_mul_div_left _ _ (Nat.pow_pos hn), Nat.add_mul_mod_self_left]
  · have he : n ^ (b - 1) = p * n * n ^ (b - 1 - a) := by
      rw [hp, ← pow_succ, ← pow_add]; congr 1; omega
    have hR : C + p * v < p * n := by nlinarith
    have : C + p * (n * Q + v) = (C + p * v) + (p * n) * Q := by ring
    rw [this, he, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hR, zero_add]

theorem setDig_eq (n x a v : ℕ) (hn : 0 < n) :
    x = x % n ^ (a - 1) + n ^ (a - 1) * (n * (x / n ^ (a - 1) / n) + x / n ^ (a - 1) % n) ∧
    setDig n x a v = x % n ^ (a - 1) + n ^ (a - 1) * (n * (x / n ^ (a - 1) / n) + v) := by
  have h1 := Nat.div_add_mod x (n ^ (a - 1))
  have h2 := Nat.div_add_mod (x / n ^ (a - 1)) n
  have hx : x = x % n ^ (a - 1) + n ^ (a - 1) * (n * (x / n ^ (a - 1) / n) + x / n ^ (a - 1) % n) := by
    rw [h2]; omega
  refine ⟨hx, ?_⟩
  unfold setDig dig
  generalize x / n ^ (a - 1) / n = Q at hx ⊢
  generalize x / n ^ (a - 1) % n = d at hx ⊢
  generalize x % n ^ (a - 1) = C at hx ⊢
  generalize n ^ (a - 1) = P at hx ⊢
  subst hx
  have e1 : P * (n * Q + d) = P * (n * Q) + d * P := by ring
  have e2 : P * (n * Q + v) = P * (n * Q) + v * P := by ring
  rw [e1, e2]
  omega

theorem dig_setDig (n x a v b : ℕ) (hn : 0 < n) (hv : v < n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dig n (setDig n x a v) b = if b = a then v else dig n x b := by
  have hp0 : 0 < n ^ (a - 1) := Nat.pow_pos hn
  obtain ⟨hx, hs⟩ := setDig_eq n x a v hn
  rw [hs, dig_shift n _ _ _ _ b a hn rfl (Nat.mod_lt _ hp0) hv ha hb]
  by_cases h : b = a
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    conv_rhs => rw [hx]
    rw [dig_shift n _ _ _ _ b a hn rfl (Nat.mod_lt _ hp0) (Nat.mod_lt _ hn) ha hb, if_neg h]

theorem setDig_lt (n x a v r : ℕ) (hn : 0 < n) (hv : v < n) (ha : 1 ≤ a) (har : a ≤ r)
    (hxr : x < n ^ r) : setDig n x a v < n ^ r := by
  have hp0 : 0 < n ^ (a - 1) := Nat.pow_pos hn
  obtain ⟨hx, hs⟩ := setDig_eq n x a v hn
  have hd : x / n ^ (a - 1) % n < n := Nat.mod_lt _ hn
  have hC : x % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp0
  have hM : n ^ r = n ^ (a - 1) * n * n ^ (r - a) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hs, hM]
  rw [hx, hM] at hxr
  generalize x / n ^ (a - 1) / n = Q at *
  generalize x / n ^ (a - 1) % n = d at *
  generalize x % n ^ (a - 1) = C at *
  generalize n ^ (a - 1) = P at *
  generalize n ^ (r - a) = M at *
  have hPn : 0 < P * n := Nat.mul_pos hp0 hn
  have hQ : Q < M := by
    by_contra hcon
    push_neg at hcon
    have : P * n * M ≤ P * n * Q := Nat.mul_le_mul_left _ hcon
    nlinarith
  have h1 : P * (v + 1) ≤ P * n := Nat.mul_le_mul_left _ hv
  have h2 : P * n * (Q + 1) ≤ P * n * M := Nat.mul_le_mul_left _ hQ
  nlinarith

theorem dig_set_same (n x a v : ℕ) (hn : 0 < n) (hv : v < n) (ha : 1 ≤ a) :
    dig n (setDig n x a v) a = v := by
  rw [dig_setDig n x a v a hn hv ha ha, if_pos rfl]

theorem dig_set_other (n x a v b : ℕ) (hn : 0 < n) (hv : v < n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hba : b ≠ a) : dig n (setDig n x a v) b = dig n x b := by
  rw [dig_setDig n x a v b hn hv ha hb, if_neg hba]

theorem const_tuple (n r p q : ℕ) (hn : 0 < n) (hp : p < n) (hq : q < n) :
    ∃ s t : ℕ, s < n ^ r ∧ t < n ^ r ∧ ∀ a : ℕ, 1 ≤ a → a ≤ r → dig n s a = p ∧ dig n t a = q := by
  have key : ∀ j : ℕ, j ≤ r → ∃ s t : ℕ, s < n ^ r ∧ t < n ^ r ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ j → dig n s a = p ∧ dig n t a = q := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, 0, Nat.pow_pos hn, Nat.pow_pos hn, fun a h1 h2 => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨s, t, hs, ht, h⟩ := ih (by omega)
      refine ⟨setDig n s (j + 1) p, setDig n t (j + 1) q, setDig_lt n s (j + 1) p r hn hp (by omega) hj hs,
        setDig_lt n t (j + 1) q r hn hq (by omega) hj ht, ?_⟩
      intro a h1 h2
      by_cases h3 : a = j + 1
      · subst h3
        exact ⟨dig_set_same n s _ p hn hp h1, dig_set_same n t _ q hn hq h1⟩
      · rw [dig_set_other n s _ p a hn hp (by omega) h1 h3, dig_set_other n t _ q a hn hq (by omega) h1 h3]
        exact h a h1 (by omega)
  exact key r le_rfl

theorem pat : ∀ (r n m m' s t : ℕ) (f : ℕ → ℕ) (B : ℕ → Prop), 1 ≤ n →
    (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q') →
    (∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → adj m (f q) (f q') = adj m' q q') →
    (∀ a : ℕ, 1 ≤ a → a ≤ r → dig n s a = f (dig n t a) ∧ ¬ B (dig n s a)) →
    ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
       adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b)) := by
  intro r n m m' s t f B hn hinj hadj hd a b ha1 ha2 hb1 hb2
  obtain ⟨hsa, hBa⟩ := hd a ha1 ha2
  obtain ⟨hsb, hBb⟩ := hd b hb1 hb2
  have hta : dig n t a < n := Nat.mod_lt _ (by omega)
  have htb : dig n t b < n := Nat.mod_lt _ (by omega)
  rw [hsa] at hBa
  rw [hsb] at hBb
  rw [hsa, hsb]
  refine ⟨⟨fun h => hinj _ _ hta htb h, fun h => by rw [h]⟩, hadj _ _ hta htb hBa hBb⟩

theorem comp : ∀ (n m m' m'' : ℕ) (f g : ℕ → ℕ) (B C : ℕ → Prop),
    (∀ q : ℕ, q < n → g q < n) →
    (∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → adj m (f q) (f q') = adj m' q q') →
    (∀ q q' : ℕ, q < n → q' < n → ¬ C (g q) → ¬ C (g q') → adj m' (g q) (g q') = adj m'' q q') →
    ∀ q q' : ℕ, q < n → q' < n → ¬ (B (f (g q)) ∨ C (g q)) → ¬ (B (f (g q')) ∨ C (g q')) →
      adj m (f (g q)) (f (g q')) = adj m'' q q' := by
  intro n m m' m'' f g B C hg hf hgc q q' hq hq' h1 h2
  push_neg at h1 h2
  rw [hf _ _ (hg q hq) (hg q' hq') h1.1 h2.1, hgc _ _ hq hq' h1.2 h2.2]

theorem reasm (n r : ℕ) (P : (ℕ → ℕ) → (ℕ → Prop) → Prop) (hn : 0 < n) (s t a v w : ℕ)
    (hs : s < n ^ r) (ht : t < n ^ r) (ha1 : 1 ≤ a) (ha2 : a ≤ r) (hv : v < n) (hw : w < n)
    (f : ℕ → ℕ) (B : ℕ → Prop) (hP : P f B)
    (hrest : ∀ b : ℕ, 1 ≤ b → b ≤ r → b ≠ a → dig n s b = f (dig n t b) ∧ ¬ B (dig n s b))
    (hva : v = f w) (hBv : ¬ B v) :
    setDig n s a v < n ^ r ∧ setDig n t a w < n ^ r ∧ ∃ (f : ℕ → ℕ) (B : ℕ → Prop), P f B ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ r → dig n (setDig n s a v) b = f (dig n (setDig n t a w) b) ∧
        ¬ B (dig n (setDig n s a v) b) := by
  refine ⟨setDig_lt n s a v r hn hv ha1 ha2 hs, setDig_lt n t a w r hn hw ha1 ha2 ht, f, B, hP, ?_⟩
  intro b hb1 hb2
  by_cases hba : b = a
  · subst hba
    rw [dig_set_same n s b v hn hv hb1, dig_set_same n t b w hn hw hb1]
    exact ⟨hva, hBv⟩
  · rw [dig_set_other n s a v b hn hv ha1 hb1 hba, dig_set_other n t a w b hn hw ha1 hb1 hba]
    exact hrest b hb1 hb2 hba

theorem bf : ∀ (r n m m' : ℕ) (P : (ℕ → ℕ) → (ℕ → Prop) → Prop), 1 ≤ r → 1 ≤ n →
    (∀ f B, P f B → (∀ q : ℕ, q < n → f q < n) ∧ (∀ p : ℕ, p < n → ∃ q : ℕ, q < n ∧ f q = p) ∧ (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q')) →
    (∀ f B, P f B → ∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → adj m (f q) (f q') = adj m' q q') →
    (∀ f B, P f B → ∀ S : Finset ℕ, S.card + 1 ≤ r → (∀ p ∈ S, p < n ∧ ¬ B p) →
      ∃ f' B', P f' B' ∧ (∀ p ∈ S, ¬ B' p) ∧ (∀ p : ℕ, p < n → B p → ¬ B' p) ∧ (∀ q : ℕ, q < n → f q ∈ S → f' q = f q) ∧ (∀ q : ℕ, q < n → B (f q) → B (f' q))) →
    (∃ f B, P f B ∧ ∃ p : ℕ, p < n ∧ ¬ B p) →
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((dig n s a = dig n s b ↔ dig n t a = dig n t b) ∧
         adj m (dig n s a) (dig n s b) = adj m' (dig n t a) (dig n t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (setDig n s a v) (setDig n t a w)) ∧
      (∃ s t : ℕ, Z s t) := by
  intro r n m m' P hr hn hbij hadj hext hex
  have hn0 : 0 < n := by omega
  have ext : ∀ (s t : ℕ) (f : ℕ → ℕ) (B : ℕ → Prop), P f B →
      (∀ a : ℕ, 1 ≤ a → a ≤ r → dig n s a = f (dig n t a) ∧ ¬ B (dig n s a)) →
      ∀ a : ℕ, 1 ≤ a → a ≤ r → ∃ (f' : ℕ → ℕ) (B' : ℕ → Prop), P f' B' ∧
        (∀ b : ℕ, 1 ≤ b → b ≤ r → b ≠ a → dig n s b = f' (dig n t b) ∧ ¬ B' (dig n s b)) ∧
        (∀ p : ℕ, p < n → B p → ¬ B' p) ∧ (∀ q : ℕ, q < n → B (f q) → B (f' q)) := by
    intro s t f B hP hd a ha1 ha2
    have hcard : (((Finset.Icc 1 r).erase a).image (fun b => dig n s b)).card + 1 ≤ r := by
      have h1 := Finset.card_image_le (s := (Finset.Icc 1 r).erase a) (f := fun b => dig n s b)
      have h2 := Finset.card_erase_of_mem (s := Finset.Icc 1 r) (Finset.mem_Icc.2 ⟨ha1, ha2⟩)
      rw [Nat.card_Icc] at h2
      omega
    have hmem : ∀ p ∈ ((Finset.Icc 1 r).erase a).image (fun b => dig n s b), p < n ∧ ¬ B p := by
      intro p hp
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_Icc] at hp
      obtain ⟨b, ⟨_, hb1, hb2⟩, rfl⟩ := hp
      exact ⟨Nat.mod_lt _ hn0, (hd b hb1 hb2).2⟩
    obtain ⟨f', B', hP', hS, hBB, hag, hmono⟩ := hext f B hP _ hcard hmem
    refine ⟨f', B', hP', ?_, hBB, hmono⟩
    intro b hb1 hb2 hba
    have hin : dig n s b ∈ ((Finset.Icc 1 r).erase a).image (fun b => dig n s b) :=
      Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hba, Finset.mem_Icc.2 ⟨hb1, hb2⟩⟩)
    have e := (hd b hb1 hb2).1
    have htb : dig n t b < n := Nat.mod_lt _ hn0
    refine ⟨?_, hS _ hin⟩
    rw [hag _ htb (e ▸ hin), e]
  obtain ⟨f0, B0, hP0, p0, hp0, hBp0⟩ := hex
  obtain ⟨q0, hq0, hfq0⟩ := (hbij f0 B0 hP0).2.1 p0 hp0
  obtain ⟨s0, t0, hs0, ht0, hc⟩ := const_tuple n r p0 q0 hn0 hp0 hq0
  refine ⟨fun s t => s < n ^ r ∧ t < n ^ r ∧ ∃ (f : ℕ → ℕ) (B : ℕ → Prop), P f B ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ r → dig n s a = f (dig n t a) ∧ ¬ B (dig n s a), ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t ⟨hs, ht, -⟩
    exact ⟨hs, ht⟩
  · rintro s t ⟨-, -, f, B, hP, hd⟩ a b ha1 ha2 hb1 hb2
    exact pat r n m m' s t f B hn (hbij f B hP).2.2 (hadj f B hP) hd a b ha1 ha2 hb1 hb2
  · rintro s t ⟨hs, ht, f, B, hP, hd⟩ a v ha1 ha2 hv
    by_cases hBv : B v
    · obtain ⟨f', B', hP', hrest, hBB, -⟩ := ext s t f B hP hd a ha1 ha2
      obtain ⟨w, hw, hfw⟩ := (hbij f' B' hP').2.1 v hv
      exact ⟨w, hw, reasm n r P hn0 s t a v w hs ht ha1 ha2 hv hw f' B' hP' hrest hfw.symm (hBB v hv hBv)⟩
    · obtain ⟨w, hw, hfw⟩ := (hbij f B hP).2.1 v hv
      exact ⟨w, hw, reasm n r P hn0 s t a v w hs ht ha1 ha2 hv hw f B hP
        (fun b h1 h2 _ => hd b h1 h2) hfw.symm hBv⟩
  · rintro s t ⟨hs, ht, f, B, hP, hd⟩ a w ha1 ha2 hw
    by_cases hBw : B (f w)
    · obtain ⟨f', B', hP', hrest, hBB, hmono⟩ := ext s t f B hP hd a ha1 ha2
      have hv := (hbij f' B' hP').1 w hw
      exact ⟨f' w, hv, reasm n r P hn0 s t a (f' w) w hs ht ha1 ha2 hv hw f' B' hP' hrest rfl
        (hBB _ hv (hmono w hw hBw))⟩
    · have hv := (hbij f B hP).1 w hw
      exact ⟨f w, hv, reasm n r P hn0 s t a (f w) w hs ht ha1 ha2 hv hw f B hP
        (fun b h1 h2 _ => hd b h1 h2) rfl hBw⟩
  · refine ⟨s0, t0, hs0, ht0, f0, B0, hP0, fun a h1 h2 => ?_⟩
    obtain ⟨e1, e2⟩ := hc a h1 h2
    rw [e1, e2]
    exact ⟨hfq0.symm, hBp0⟩

end PEqualNP.Outside.L_lib_25391_aux

theorem PEqualNP.Outside.L_lib_25391 : (
  (∀ (r n m m' : ℕ) (P : (ℕ → ℕ) → (ℕ → Prop) → Prop), 1 ≤ r → 1 ≤ n →
    (∀ f B, P f B → (∀ q : ℕ, q < n → f q < n) ∧ (∀ p : ℕ, p < n → ∃ q : ℕ, q < n ∧ f q = p) ∧ (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q')) →
    (∀ f B, P f B → ∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → PEqualNP.UniformTemplate.adj m (f q) (f q') = PEqualNP.UniformTemplate.adj m' q q') →
    (∀ f B, P f B → ∀ S : Finset ℕ, S.card + 1 ≤ r → (∀ p ∈ S, p < n ∧ ¬ B p) →
      ∃ f' B', P f' B' ∧ (∀ p ∈ S, ¬ B' p) ∧ (∀ p : ℕ, p < n → B p → ¬ B' p) ∧ (∀ q : ℕ, q < n → f q ∈ S → f' q = f q) ∧ (∀ q : ℕ, q < n → B (f q) → B (f' q))) →
    (∃ f B, P f B ∧ ∃ p : ℕ, p < n ∧ ¬ B p) →
    ∃ Z : ℕ → ℕ → Prop,
      (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
      (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
         PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))) ∧
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) ∧
      (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) ∧
      (∃ s t : ℕ, Z s t)) ∧ (∀ (r n m m' s t : ℕ) (f : ℕ → ℕ) (B : ℕ → Prop), 1 ≤ n →
    (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q') →
    (∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → PEqualNP.UniformTemplate.adj m (f q) (f q') = PEqualNP.UniformTemplate.adj m' q q') →
    (∀ a : ℕ, 1 ≤ a → a ≤ r → PEqualNP.UniformTemplate.dig n s a = f (PEqualNP.UniformTemplate.dig n t a) ∧ ¬ B (PEqualNP.UniformTemplate.dig n s a)) →
    ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
       PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))) ∧ (∀ (n m m' m'' : ℕ) (f g : ℕ → ℕ) (B C : ℕ → Prop),
    (∀ q : ℕ, q < n → g q < n) →
    (∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → PEqualNP.UniformTemplate.adj m (f q) (f q') = PEqualNP.UniformTemplate.adj m' q q') →
    (∀ q q' : ℕ, q < n → q' < n → ¬ C (g q) → ¬ C (g q') → PEqualNP.UniformTemplate.adj m' (g q) (g q') = PEqualNP.UniformTemplate.adj m'' q q') →
    ∀ q q' : ℕ, q < n → q' < n → ¬ (B (f (g q)) ∨ C (g q)) → ¬ (B (f (g q')) ∨ C (g q')) →
      PEqualNP.UniformTemplate.adj m (f (g q)) (f (g q')) = PEqualNP.UniformTemplate.adj m'' q q')
  ) := by
  exact ⟨PEqualNP.Outside.L_lib_25391_aux.bf, PEqualNP.Outside.L_lib_25391_aux.pat,
    PEqualNP.Outside.L_lib_25391_aux.comp⟩
