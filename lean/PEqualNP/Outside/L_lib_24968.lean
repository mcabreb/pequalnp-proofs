import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24968_aux

open PEqualNP.UniformTemplate

theorem testBit_foldl (p : ℕ → Bool) (l : List ℕ) (acc s : ℕ) :
    Nat.testBit (l.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) acc) s
      = (Nat.testBit acc s || (decide (s ∈ l) && p s)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases hs : s = x
    · subst hs
      by_cases hx : p s <;> simp [hx, Nat.testBit_or, Nat.one_shiftLeft]
    · by_cases hx : p x
      · simp [hx, hs, Nat.testBit_or, Nat.one_shiftLeft, Ne.symm hs]
      · simp [hx, hs]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (s : ℕ) :
    Nat.testBit (maskOf N p) s = (decide (s < N) && p s) := by
  unfold maskOf
  rw [testBit_foldl]
  simp

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  simp
  omega

def Ok (r : ℕ) : Rule → Prop
  | .E a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .eq a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .lt _ _ => False
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | _ => True

theorem wf_ok (r d : ℕ) : ∀ (rules : List Rule) (j : ℕ), wfAux r d false j rules = true →
    ∀ rl ∈ rules, Ok r rl := by
  intro rules
  induction rules with
  | nil => intro j _ rl h; simp at h
  | cons x xs ih =>
    intro j h rl hrl
    simp only [wfAux, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hrl with h1 | h1
    · subst h1
      cases rl <;> simp_all [Ok]
    · exact ih (j + 1) h.2 rl h1

theorem getD_rel {P : ℕ → ℕ → Prop} (h0 : P 0 0) : ∀ {l l' : List ℕ}, List.Forall₂ P l l' →
    ∀ k, P (l.getD k 0) (l'.getD k 0)
  | _, _, .nil, k => by simpa using h0
  | _, _, .cons h hr, k => by
    cases k with
    | zero => simpa using h
    | succ k => simpa using getD_rel h0 hr k

theorem forall2_append {P : ℕ → ℕ → Prop} : ∀ {l l' : List ℕ}, List.Forall₂ P l l' →
    ∀ x x', P x x' → List.Forall₂ P (l ++ [x]) (l' ++ [x'])
  | _, _, .nil, x, x', h => by simpa using h
  | _, _, .cons h hr, x, x', hx => List.Forall₂.cons h (forall2_append hr x x' hx)

theorem setDig_mod (n j x d s : ℕ) (hn : 0 < n) (hd : d < n)
    (hxs : x % n ^ j = s % n ^ j) (hsd : d = s / n ^ j % n) :
    setDig n x (j + 1) d % n ^ (j + 1) = s % n ^ (j + 1) := by
  have hp : 0 < n ^ j := Nat.pow_pos hn
  have hsd' : setDig n x (j + 1) d = x - (x / n ^ j % n) * n ^ j + d * n ^ j := by
    simp [setDig, dig]
  rw [hsd', pow_succ]
  generalize n ^ j = p at *
  have h1 := Nat.div_add_mod x (p * n)
  have h2 : x % (p * n) = x % p + p * (x / p % n) := Nat.mod_mul
  have h3 : s % (p * n) = s % p + p * (s / p % n) := Nat.mod_mul
  rw [h3, ← hsd, ← hxs]
  have hB : x / p % n < n := Nat.mod_lt _ hn
  have hC : x % p < p := Nat.mod_lt _ hp
  generalize x / p % n = B at *
  generalize x / (p * n) = A at *
  generalize x % p = C at *
  have e : x - B * p + d * p = (C + p * d) + (p * n) * A := by
    have : p * B = B * p := Nat.mul_comm _ _
    have : p * d = d * p := Nat.mul_comm _ _
    omega
  rw [e, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have : p * d + p ≤ p * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd
  omega

theorem total (n r : ℕ) (hn : 1 ≤ n) (W : ℕ → ℕ → Prop) (hb : ∀ s t, W s t → s < n ^ r)
    (hf : ∀ s t, W s t → ∀ a v, 1 ≤ a → a ≤ r → v < n → ∃ t', W (setDig n s a v) t')
    (s0 t0 : ℕ) (h0 : W s0 t0) : ∀ s < n ^ r, ∃ t, W s t := by
  intro s hs
  have key : ∀ j ≤ r, ∃ s1 t1, W s1 t1 ∧ s1 % n ^ j = s % n ^ j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨s0, t0, h0, by simp [Nat.mod_one]⟩
    | succ j ih =>
      intro hj
      obtain ⟨s1, t1, hw, hm⟩ := ih (by omega)
      obtain ⟨t2, ht2⟩ := hf s1 t1 hw (j + 1) (s / n ^ j % n) (by omega) hj (Nat.mod_lt _ (by omega))
      exact ⟨_, t2, ht2, setDig_mod n j s1 _ s (by omega) (Nat.mod_lt _ (by omega)) hm rfl⟩
  obtain ⟨s1, t1, hw, hm⟩ := key r le_rfl
  have : s1 = s := by
    rw [Nat.mod_eq_of_lt (hb _ _ hw), Nat.mod_eq_of_lt hs] at hm
    exact hm
  exact ⟨t1, this ▸ hw⟩

theorem full (x N : ℕ) (hx : x < 2 ^ N) : x = 2 ^ N - 1 ↔ ∀ s < N, Nat.testBit x s = true := by
  constructor
  · rintro rfl s hs
    simp [Nat.testBit_two_pow_sub_one, hs]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · simp [h i hi, hi]
    · simp only [hi, decide_false]
      apply Nat.testBit_eq_false_of_lt
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi))


def Rl (n n' r : ℕ) (Z : ℕ → ℕ → Prop) (x x' : ℕ) : Prop :=
  x < 2 ^ (n ^ r) ∧ x' < 2 ^ (n' ^ r) ∧ ∀ s t, Z s t → Nat.testBit x s = Nat.testBit x' t

theorem rl_zero (n n' r : ℕ) (Z : ℕ → ℕ → Prop) : Rl n n' r Z 0 0 :=
  ⟨by positivity, by positivity, by simp⟩

theorem rl_get (n n' r : ℕ) (Z : ℕ → ℕ → Prop) {l l' : List ℕ}
    (h : List.Forall₂ (Rl n n' r Z) l l') (i : ℕ) : Rl n n' r Z (getRel l i) (getRel l' i) :=
  getD_rel (rl_zero n n' r Z) h (i - 1)

theorem eval_rel (r n n' m m' : ℕ) (Z : ℕ → ℕ → Prop)
    (hb : ∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r)
    (hloc : ∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((dig n s a = dig n s b ↔ dig n' t a = dig n' t b) ∧
       adj m (dig n s a) (dig n s b) = adj m' (dig n' t a) (dig n' t b)))
    (hforth : ∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧
      Z (setDig n s a v) (setDig n' t a w))
    (hback : ∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n' → ∃ v : ℕ, v < n ∧
      Z (setDig n s a v) (setDig n' t a w))
    (rl : Rule) (hok : Ok r rl) (prv prv' cur cur' : List ℕ)
    (hp : List.Forall₂ (Rl n n' r Z) prv prv') (hc : List.Forall₂ (Rl n n' r Z) cur cur') :
    Rl n n' r Z (evalRule n r m prv cur rl) (evalRule n' r m' prv' cur' rl) := by
  cases rl with
  | E a b =>
    refine ⟨maskOf_lt _ _, maskOf_lt _ _, ?_⟩
    intro s t hz
    simp only [evalRule, testBit_maskOf, (hb s t hz).1, (hb s t hz).2, decide_true, Bool.true_and]
    exact (hloc s t hz a b hok.1.1 hok.1.2 hok.2.1 hok.2.2).2
  | eq a b =>
    refine ⟨maskOf_lt _ _, maskOf_lt _ _, ?_⟩
    intro s t hz
    simp only [evalRule, testBit_maskOf, (hb s t hz).1, (hb s t hz).2, decide_true, Bool.true_and]
    have := (hloc s t hz a b hok.1.1 hok.1.2 hok.2.1 hok.2.2).1
    rw [Bool.eq_iff_iff]
    simpa [beq_iff_eq] using this
  | lt a b => exact hok.elim
  | and i k =>
    obtain ⟨h1, h1', h1b⟩ := rl_get n n' r Z hc i
    obtain ⟨h2, h2', h2b⟩ := rl_get n n' r Z hc k
    refine ⟨Nat.and_lt_two_pow _ h2, Nat.and_lt_two_pow _ h2', ?_⟩
    intro s t hz
    simp only [evalRule, Nat.testBit_and, h1b s t hz, h2b s t hz]
  | or i k =>
    obtain ⟨h1, h1', h1b⟩ := rl_get n n' r Z hc i
    obtain ⟨h2, h2', h2b⟩ := rl_get n n' r Z hc k
    refine ⟨Nat.or_lt_two_pow h1 h2, Nat.or_lt_two_pow h1' h2', ?_⟩
    intro s t hz
    simp only [evalRule, Nat.testBit_or, h1b s t hz, h2b s t hz]
  | not i =>
    obtain ⟨h1, h1', h1b⟩ := rl_get n n' r Z hc i
    refine ⟨Nat.xor_lt_two_pow (Nat.sub_lt (by positivity) one_pos) h1,
      Nat.xor_lt_two_pow (Nat.sub_lt (by positivity) one_pos) h1', ?_⟩
    intro s t hz
    simp only [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, (hb s t hz).1, (hb s t hz).2,
      decide_true, h1b s t hz]
  | ex a i =>
    obtain ⟨h1, h1', h1b⟩ := rl_get n n' r Z hc i
    refine ⟨maskOf_lt _ _, maskOf_lt _ _, ?_⟩
    intro s t hz
    simp only [evalRule, testBit_maskOf, (hb s t hz).1, (hb s t hz).2, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, hbit⟩
      obtain ⟨w, hw, hz'⟩ := hforth s t hz a v hok.1 hok.2 hv
      exact ⟨w, hw, by rw [← h1b _ _ hz']; exact hbit⟩
    · rintro ⟨w, hw, hbit⟩
      obtain ⟨v, hv, hz'⟩ := hback s t hz a w hok.1 hok.2 hw
      exact ⟨v, hv, by rw [h1b _ _ hz']; exact hbit⟩
  | prev i => exact rl_get n n' r Z hp i


theorem round_rel (r n n' m m' : ℕ) (Z : ℕ → ℕ → Prop)
    (hev : ∀ rl, Ok r rl → ∀ prv prv' cur cur' : List ℕ,
      List.Forall₂ (Rl n n' r Z) prv prv' → List.Forall₂ (Rl n n' r Z) cur cur' →
      Rl n n' r Z (evalRule n r m prv cur rl) (evalRule n' r m' prv' cur' rl))
    (prv prv' : List ℕ) (hp : List.Forall₂ (Rl n n' r Z) prv prv') :
    ∀ (rules : List Rule), (∀ rl ∈ rules, Ok r rl) → ∀ cur cur' : List ℕ,
      List.Forall₂ (Rl n n' r Z) cur cur' →
      List.Forall₂ (Rl n n' r Z)
        (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
        (rules.foldl (fun cur rl => cur ++ [evalRule n' r m' prv' cur rl]) cur') := by
  intro rules
  induction rules with
  | nil => intro _ cur cur' h; simpa using h
  | cons x xs ih =>
    intro hok cur cur' h
    simp only [List.foldl_cons]
    apply ih (fun rl hrl => hok rl (List.mem_cons_of_mem _ hrl))
    exact forall2_append h _ _ (hev x (hok x List.mem_cons_self) prv prv' cur cur' hp h)

theorem iter_rel (r n n' m m' : ℕ) (Z : ℕ → ℕ → Prop) (rules : List Rule)
    (hok : ∀ rl ∈ rules, Ok r rl)
    (hev : ∀ rl, Ok r rl → ∀ prv prv' cur cur' : List ℕ,
      List.Forall₂ (Rl n n' r Z) prv prv' → List.Forall₂ (Rl n n' r Z) cur cur' →
      Rl n n' r Z (evalRule n r m prv cur rl) (evalRule n' r m' prv' cur' rl)) :
    ∀ (k : ℕ) (l l' : List ℕ), List.Forall₂ (Rl n n' r Z) l l' →
      List.Forall₂ (Rl n n' r Z) (iter n r m rules k l) (iter n' r m' rules k l') := by
  intro k
  induction k with
  | zero => intro l l' h; simpa [iter] using h
  | succ k ih =>
    intro l l' h
    simp only [iter]
    exact ih _ _ (round_rel r n n' m m' Z hev l l' h rules hok [] [] List.Forall₂.nil)

theorem init_rel (n n' r : ℕ) (Z : ℕ → ℕ → Prop) :
    ∀ (rules : List Rule), List.Forall₂ (Rl n n' r Z) (rules.map fun _ => 0) (rules.map fun _ => 0)
  | [] => List.Forall₂.nil
  | _ :: xs => List.Forall₂.cons (rl_zero n n' r Z) (init_rel n n' r Z xs)

end PEqualNP.Outside.L_lib_24968_aux


theorem PEqualNP.Outside.L_lib_24968 : (∀ (r n n' m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
  PEqualNP.UniformTemplate.WellFormed r false rules = true →
  1 ≤ n → 1 ≤ n' →
  (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r) →
  (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n' t a = PEqualNP.UniformTemplate.dig n' t b) ∧
     PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n' t a) (PEqualNP.UniformTemplate.dig n' t b))) →
  (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n' → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∃ s t : ℕ, Z s t) →
  ∀ k : ℕ, (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n ^ r) - 1 ↔
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n' r m' rules k (rules.map fun _ => 0)) rules.length = 2 ^ (n' ^ r) - 1)) := by
  intro r n n' m m' rules Z hwf hn hn' hb hloc hforth hback hne k
  have hok : ∀ rl ∈ rules, PEqualNP.Outside.L_lib_24968_aux.Ok r rl := by
    simp only [PEqualNP.UniformTemplate.WellFormed, Bool.and_eq_true] at hwf
    exact PEqualNP.Outside.L_lib_24968_aux.wf_ok r rules.length rules 0 hwf.2
  have hF := PEqualNP.Outside.L_lib_24968_aux.iter_rel r n n' m m' Z rules hok
    (fun rl h prv prv' cur cur' hp hc =>
      PEqualNP.Outside.L_lib_24968_aux.eval_rel r n n' m m' Z hb hloc hforth hback rl h prv prv' cur cur' hp hc)
    k _ _ (PEqualNP.Outside.L_lib_24968_aux.init_rel n n' r Z rules)
  obtain ⟨hx, hx', hbits⟩ := PEqualNP.Outside.L_lib_24968_aux.rl_get n n' r Z hF rules.length
  obtain ⟨s0, t0, h0⟩ := hne
  have htot := PEqualNP.Outside.L_lib_24968_aux.total n r hn Z (fun s t h => (hb s t h).1)
    (fun s t h a v h1 h2 hv => by
      obtain ⟨w, _, hz⟩ := hforth s t h a v h1 h2 hv
      exact ⟨_, hz⟩) s0 t0 h0
  have htot' := PEqualNP.Outside.L_lib_24968_aux.total n' r hn' (fun t s => Z s t) (fun t s h => (hb s t h).2)
    (fun t s h a w h1 h2 hw => by
      obtain ⟨v, _, hz⟩ := hback s t h a w h1 h2 hw
      exact ⟨_, hz⟩) t0 s0 h0
  rw [PEqualNP.Outside.L_lib_24968_aux.full _ _ hx, PEqualNP.Outside.L_lib_24968_aux.full _ _ hx']
  constructor
  · intro h t ht
    obtain ⟨s, hs⟩ := htot' t ht
    rw [← hbits s t hs]
    exact h s (hb s t hs).1
  · intro h s hs
    obtain ⟨t, ht⟩ := htot s hs
    rw [hbits s t ht]
    exact h t (hb s t ht).2
