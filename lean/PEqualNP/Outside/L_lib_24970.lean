import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24970_aux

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

theorem gen : (∀ (r n n' m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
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
  have hok : ∀ rl ∈ rules, Ok r rl := by
    simp only [PEqualNP.UniformTemplate.WellFormed, Bool.and_eq_true] at hwf
    exact wf_ok r rules.length rules 0 hwf.2
  have hF := iter_rel r n n' m m' Z rules hok
    (fun rl h prv prv' cur cur' hp hc =>
      eval_rel r n n' m m' Z hb hloc hforth hback rl h prv prv' cur cur' hp hc)
    k _ _ (init_rel n n' r Z rules)
  obtain ⟨hx, hx', hbits⟩ := rl_get n n' r Z hF rules.length
  obtain ⟨s0, t0, h0⟩ := hne
  have htot := total n r hn Z (fun s t h => (hb s t h).1)
    (fun s t h a v h1 h2 hv => by
      obtain ⟨w, _, hz⟩ := hforth s t h a v h1 h2 hv
      exact ⟨_, hz⟩) s0 t0 h0
  have htot' := total n' r hn' (fun t s => Z s t) (fun t s h => (hb s t h).2)
    (fun t s h a w h1 h2 hw => by
      obtain ⟨v, _, hz⟩ := hback s t h a w h1 h2 hw
      exact ⟨_, hz⟩) t0 s0 h0
  rw [full _ _ hx, full _ _ hx']
  constructor
  · intro h t ht
    obtain ⟨s, hs⟩ := htot' t ht
    rw [← hbits s t hs]
    exact h s (hb s t hs).1
  · intro h s hs
    obtain ⟨t, ht⟩ := htot s hs
    rw [hbits s t ht]
    exact h t (hb s t ht).2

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

theorem tri_lt (hi lo p : ℕ) (hl : lo < hi) : hi * (hi - 1) / 2 + lo < p * (p - 1) / 2 ↔ hi < p := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : p * (p - 1) / 2 ≤ hi * (hi - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hc (Nat.sub_le_sub_right hc 1))
    omega
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, hi = k + 1 := ⟨hi - 1, by omega⟩
    have e : (k + 1) * (k + 1 - 1) / 2 + (k + 1) = ((k + 1) * k + 2 * (k + 1)) / 2 := by
      rw [Nat.add_mul_div_left _ _ (by norm_num)]; simp
    have hle : (k + 1) * k + 2 * (k + 1) ≤ p * (p - 1) := by
      have : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by ring
      rw [this]; exact Nat.mul_le_mul (by omega) (by omega)
    have : ((k + 1) * k + 2 * (k + 1)) / 2 ≤ p * (p - 1) / 2 := Nat.div_le_div_right hle
    omega

theorem adj_clique (p u v : ℕ) :
    adj (2 ^ (p * (p - 1) / 2) - 1) u v = (u != v && (decide (u < p) && decide (v < p))) := by
  unfold adj
  rw [Nat.testBit_two_pow_sub_one]
  by_cases huv : u = v
  · simp [huv]
  · have hb : (u != v) = true := by simpa using huv
    rw [hb, Bool.true_and, Bool.true_and]
    unfold pairIdx
    simp only
    have hl : min u v < max u v := by
      rcases lt_or_gt_of_ne huv with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, h]
      · simp [min_eq_right h.le, max_eq_left h.le, h]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    rw [tri_lt _ _ _ hl, max_lt_iff]

def Zc (N r p q : ℕ) (s t : ℕ) : Prop :=
  s < N ^ r ∧ t < N ^ r ∧ ∀ i j : ℕ, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r →
    ((dig N s i = dig N s j ↔ dig N t i = dig N t j) ∧ (dig N s i < p ↔ dig N t i < q))

theorem zc_flip (N r p q s t : ℕ) (h : Zc N r p q s t) : Zc N r q p t s :=
  ⟨h.2.1, h.1, fun i j a b c d => ⟨(h.2.2 i j a b c d).1.symm, (h.2.2 i j a b c d).2.symm⟩⟩

theorem zc_forth (N r p q : ℕ) (hq : r ≤ q) (hqN : q + r ≤ N) (s t : ℕ) (hz : Zc N r p q s t)
    (a v : ℕ) (ha1 : 1 ≤ a) (har : a ≤ r) (hv : v < N) :
    ∃ w, w < N ∧ Zc N r p q (setDig N s a v) (setDig N t a w) := by
  have hN : 0 < N := by omega
  obtain ⟨hs, ht, hzz⟩ := hz
  have hw : ∃ w, w < N ∧ (v < p ↔ w < q) ∧
      ∀ c, 1 ≤ c → c ≤ r → c ≠ a → (v = dig N s c ↔ w = dig N t c) := by
    by_cases h : ∃ c, 1 ≤ c ∧ c ≤ r ∧ c ≠ a ∧ dig N s c = v
    · obtain ⟨c, hc1, hcr, hca, hcv⟩ := h
      refine ⟨dig N t c, Nat.mod_lt _ hN, ?_, ?_⟩
      · rw [← hcv]; exact (hzz c c hc1 hcr hc1 hcr).2
      · intro c' h1 h2 _
        rw [← hcv]
        exact (hzz c c' hc1 hcr h1 h2).1
    · push_neg at h
      let T := ((Finset.Icc 1 r).erase a).image (fun c => dig N t c)
      let U := if v < p then Finset.range q else Finset.Ico q N
      have hT : T.card < U.card := by
        have h1 : T.card ≤ r - 1 := by
          calc T.card ≤ ((Finset.Icc 1 r).erase a).card := Finset.card_image_le
          _ = r - 1 := by
            rw [Finset.card_erase_of_mem (by simp; omega)]; simp
        have h2 : r ≤ U.card := by
          simp only [U]; split_ifs <;> simp <;> omega
        omega
      obtain ⟨w, hwU, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
      refine ⟨w, ?_, ?_, ?_⟩
      · simp only [U] at hwU; split_ifs at hwU <;> simp at hwU <;> omega
      · simp only [U] at hwU
        split_ifs at hwU with hvp <;> simp at hwU <;> simp [hvp] <;> omega
      · intro c h1 h2 h3
        constructor
        · intro e; exact absurd e.symm (h c h1 h2 h3)
        · intro e
          exfalso
          apply hwT
          simp only [T, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc]
          exact ⟨c, ⟨h3, h1, h2⟩, e.symm⟩
  obtain ⟨w, hwN, hwp, hwc⟩ := hw
  refine ⟨w, hwN, setDig_lt N s a v r hN hv ha1 har hs, setDig_lt N t a w r hN hwN ha1 har ht, ?_⟩
  intro i j hi1 hir hj1 hjr
  rw [dig_setDig N s a v i hN hv ha1 hi1, dig_setDig N s a v j hN hv ha1 hj1,
    dig_setDig N t a w i hN hwN ha1 hi1, dig_setDig N t a w j hN hwN ha1 hj1]
  by_cases hia : i = a <;> by_cases hja : j = a
  · simp only [hia, hja, ↓reduceIte]; exact ⟨by simp, hwp⟩
  · simp only [hia, hja, ↓reduceIte]; exact ⟨hwc j hj1 hjr hja, hwp⟩
  · simp only [hia, hja, ↓reduceIte]
    exact ⟨by rw [eq_comm, hwc i hi1 hir hia, eq_comm], (hzz i i hi1 hir hi1 hir).2⟩
  · simp only [hia, hja, ↓reduceIte]; exact hzz i j hi1 hir hj1 hjr

end PEqualNP.Outside.L_lib_24970_aux

theorem PEqualNP.Outside.L_lib_24970 : (∀ (r p q a b : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r false rules = true → r ≤ p → r ≤ q → r ≤ a → r ≤ b → p + a = q + b → 1 ≤ p + a →
  PEqualNP.UniformTemplate.answer (p + a) r (2 ^ (p * (p - 1) / 2) - 1) rules = PEqualNP.UniformTemplate.answer (p + a) r (2 ^ (q * (q - 1) / 2) - 1) rules) := by
  intro r p q a b rules hwf hrp hrq hra hrb hN h1
  have key := PEqualNP.Outside.L_lib_24970_aux.gen r (p + a) (p + a) (2 ^ (p * (p - 1) / 2) - 1)
    (2 ^ (q * (q - 1) / 2) - 1) rules (PEqualNP.Outside.L_lib_24970_aux.Zc (p + a) r p q) hwf h1 h1
    (fun s t hz => ⟨hz.1, hz.2.1⟩)
    (fun s t hz i j hi1 hir hj1 hjr => by
      have e1 := (hz.2.2 i j hi1 hir hj1 hjr).1
      have e2 := (hz.2.2 i j hi1 hir hj1 hjr).2
      have e3 := (hz.2.2 j i hj1 hjr hi1 hir).2
      refine ⟨e1, ?_⟩
      rw [PEqualNP.Outside.L_lib_24970_aux.adj_clique, PEqualNP.Outside.L_lib_24970_aux.adj_clique,
        Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      rw [e1, e2, e3])
    (fun s t hz i v hi1 hir hv =>
      PEqualNP.Outside.L_lib_24970_aux.zc_forth (p + a) r p q hrq (by omega) s t hz i v hi1 hir hv)
    (fun s t hz i w hi1 hir hw => by
      obtain ⟨v, hv, hz'⟩ := PEqualNP.Outside.L_lib_24970_aux.zc_forth (p + a) r q p hrp (by omega) t s
        (PEqualNP.Outside.L_lib_24970_aux.zc_flip _ _ _ _ _ _ hz) i w hi1 hir hw
      exact ⟨v, hv, PEqualNP.Outside.L_lib_24970_aux.zc_flip _ _ _ _ _ _ hz'⟩)
    ⟨0, 0, Nat.pow_pos (by omega), Nat.pow_pos (by omega),
      fun i j hi1 hir _ _ => by simp [PEqualNP.UniformTemplate.dig]; omega⟩
    (rules.length * (p + a) ^ r)
  simp only [PEqualNP.UniformTemplate.answer]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact key
