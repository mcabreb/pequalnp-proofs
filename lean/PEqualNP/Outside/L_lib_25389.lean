import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25389
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem maskOf_ext {N : Nat} {p q : Nat → Bool} (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf, tb_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

theorem and_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem or_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf]; simp

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    maskOf N p = 2 ^ N - 1 ↔ ∀ t, t < N → p t = true := by
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [tb_maskOf, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [tb_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]
def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm

theorem setDig_enc1 {n x y z : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z) 1 v = enc n v y z := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, show 1 - 1 = 0 from rfl, pow_zero, Nat.mul_one]
  omega

abbrev Pr := Nat → Nat → Nat → Bool

def ff : Pr := fun _ _ _ => false

def sel (a x y z : Nat) : Nat := if a = 1 then x else if a = 2 then y else z

def exv (n a : Nat) (P : Pr) : Pr := fun x y z =>
  (List.range n).any fun v => if a = 1 then P v y z else if a = 2 then P x v z else P x y v

def semR (n m : Nat) (Q : Nat → Pr) (cur : List Pr) : Rule → Pr
  | .E a b => fun x y z => adj m (sel a x y z) (sel b x y z)
  | .eq a b => fun x y z => (sel a x y z == sel b x y z)
  | .lt a b => fun x y z => decide (sel a x y z < sel b x y z)
  | .and i k => fun x y z => cur.getD (i - 1) ff x y z && cur.getD (k - 1) ff x y z
  | .or i k => fun x y z => cur.getD (i - 1) ff x y z || cur.getD (k - 1) ff x y z
  | .not i => fun x y z => !(cur.getD (i - 1) ff x y z)
  | .ex a i => exv n a (cur.getD (i - 1) ff)
  | .prev i => Q i

def semRound (n m : Nat) (Q : Nat → Pr) (rules : List Rule) (cur : List Pr) : List Pr :=
  rules.foldl (fun c rl => c ++ [semR n m Q c rl]) cur

def mk (n : Nat) (P : Pr) : Nat := maskOf (n ^ 3) (fun t => P (dig n t 1) (dig n t 2) (dig n t 3))

def good : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3)
  | .eq a b => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3)
  | .lt a b => decide (1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3)
  | .ex a _ => decide (1 ≤ a ∧ a ≤ 3)
  | _ => true

theorem getRel_map (n : Nat) (cur : List Pr) (i : Nat) :
    getRel (cur.map (mk n)) i = mk n (cur.getD (i - 1) ff) := by
  unfold getRel
  have h0 : mk n ff = 0 := maskOf_false _
  rw [← h0, List.getD_map]

theorem dig_sel (n t a : Nat) (ha : 1 ≤ a ∧ a ≤ 3) :
    dig n t a = sel a (dig n t 1) (dig n t 2) (dig n t 3) := by
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl <;> simp [sel]

theorem tb_mk_enc {n x y z : Nat} (P : Pr) (hx : x < n) (hy : y < n) (hz : z < n) :
    (mk n P).testBit (enc n x y z) = P x y z := by
  unfold mk
  rw [tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
  simp [enc_lt hx hy hz]

theorem any_congr' {n : Nat} {f g : Nat → Bool} (h : ∀ v, v < n → f v = g v) :
    (List.range n).any f = (List.range n).any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h'⟩; exact ⟨v, hv, (h v hv) ▸ h'⟩
  · rintro ⟨v, hv, h'⟩; exact ⟨v, hv, (h v hv).symm ▸ h'⟩

theorem eval_mk (n m : Nat) (prv : List Nat) (Q : Nat → Pr) (cur : List Pr) (rl : Rule)
    (hg : good rl = true) (hp : ∀ i, rl = .prev i → getRel prv i = mk n (Q i)) :
    evalRule n 3 m prv (cur.map (mk n)) rl = mk n (semR n m Q cur rl) := by
  cases rl with
  | E a b =>
    simp only [good, decide_eq_true_eq] at hg
    unfold evalRule semR mk; apply maskOf_ext; intro t _
    rw [dig_sel n t a ⟨hg.1, hg.2.1⟩, dig_sel n t b ⟨hg.2.2.1, hg.2.2.2⟩]
  | eq a b =>
    simp only [good, decide_eq_true_eq] at hg
    unfold evalRule semR mk; apply maskOf_ext; intro t _
    rw [dig_sel n t a ⟨hg.1, hg.2.1⟩, dig_sel n t b ⟨hg.2.2.1, hg.2.2.2⟩]
  | lt a b =>
    simp only [good, decide_eq_true_eq] at hg
    unfold evalRule semR mk; apply maskOf_ext; intro t _
    rw [dig_sel n t a ⟨hg.1, hg.2.1⟩, dig_sel n t b ⟨hg.2.2.1, hg.2.2.2⟩]
  | and i k =>
    simp only [evalRule, semR, getRel_map]; unfold mk; rw [and_maskOf]
  | or i k =>
    simp only [evalRule, semR, getRel_map]; unfold mk; rw [or_maskOf]
  | not i =>
    simp only [evalRule, semR, getRel_map]; unfold mk; rw [not_maskOf]
  | prev i => exact hp i rfl
  | ex a i =>
    simp only [good, decide_eq_true_eq] at hg
    simp only [evalRule, semR, getRel_map]
    conv => rhs; unfold mk
    apply maskOf_ext; intro t ht
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
    rw [dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
    unfold exv
    apply any_congr'
    intro v hv
    rcases (show a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl
    · rw [setDig_enc1 v hx, tb_mk_enc _ hv hy hz]; rfl
    · rw [setDig_enc2 v hx hy, tb_mk_enc _ hx hv hz]; rfl
    · rw [setDig_enc3 v hx hy hz, tb_mk_enc _ hx hy hv]; rfl

theorem round_mk (n m : Nat) (prv : List Nat) (Q : Nat → Pr) :
    ∀ (rules : List Rule) (cur : List Pr), (∀ rl ∈ rules, good rl = true) →
      (∀ i, Rule.prev i ∈ rules → getRel prv i = mk n (Q i)) →
      rules.foldl (fun c rl => c ++ [evalRule n 3 m prv c rl]) (cur.map (mk n)) =
        (semRound n m Q rules cur).map (mk n) := by
  intro rules
  induction rules with
  | nil => intro cur _ _; rfl
  | cons rl rest ih =>
    intro cur hg hp
    simp only [List.foldl_cons, semRound]
    rw [eval_mk n m prv Q cur rl (hg rl (by simp)) (fun i h => hp i (by simp [h]))]
    rw [show cur.map (mk n) ++ [mk n (semR n m Q cur rl)] = (cur ++ [semR n m Q cur rl]).map (mk n) by simp]
    exact ih _ (fun r h => hg r (by simp [h])) (fun i h => hp i (by simp [h]))

theorem iter_succR (n r m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n r m rl (k + 1) s = UniformTemplate.round n r m rl (iter n r m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n r m rl s)

def TB : List Rule := [Rule.eq 1 3, Rule.lt 5 2, Rule.lt 4 5, Rule.and 2 3, Rule.lt 4 2, Rule.ex 5 4, Rule.not 6, Rule.and 5 7, Rule.and 1 8]

def pB4 (n : Nat) : Nat → Bool := fun t => decide (dig n t 5 < dig n t 2) && decide (dig n t 4 < dig n t 5)

def pB (n : Nat) : Nat → Bool := fun t =>
  (dig n t 1 == dig n t 3) && (decide (dig n t 4 < dig n t 2) &&
    !((List.range n).any fun v => (maskOf (n ^ 5) (pB4 n)).testBit (setDig n t 5 v)))

theorem roundB (n m : Nat) (s : List Nat) :
    getRel (UniformTemplate.round n 5 m TB s) 9 = maskOf (n ^ 5) (pB n) := by
  show maskOf (n ^ 5) (fun t => dig n t 1 == dig n t 3) &&& (maskOf (n ^ 5) (fun t => decide (dig n t 4 < dig n t 2)) &&&
    ((2 ^ (n ^ 5) - 1) ^^^ maskOf (n ^ 5) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 5) (fun t => decide (dig n t 5 < dig n t 2)) &&& maskOf (n ^ 5) (fun t => decide (dig n t 4 < dig n t 5))).testBit (setDig n t 5 v)))) = _
  rw [and_maskOf (n ^ 5) (fun t => decide (dig n t 5 < dig n t 2)), not_maskOf, and_maskOf, and_maskOf]
  rfl

theorem digL {n t0 a q : Nat} (h0 : 0 < n) :
    dig n (t0 + n ^ (a - 1) * (n * q)) a = dig n t0 a := by
  unfold dig
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos h0), Nat.add_mul_mod_self_left]

theorem dig5 {n t0 x : Nat} (ht0 : t0 < n ^ 4) (hx : x < n) : dig n (t0 + n ^ 4 * x) 5 = x := by
  unfold dig
  have h0 : 0 < n ^ 4 := by omega
  show (t0 + n ^ 4 * x) / n ^ 4 % n = x
  rw [Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt ht0, Nat.zero_add, Nat.mod_eq_of_lt hx]

theorem setDig5 {n t0 x v : Nat} (ht0 : t0 < n ^ 4) (hx : x < n) :
    setDig n (t0 + n ^ 4 * x) 5 v = t0 + n ^ 4 * v := by
  unfold setDig
  rw [dig5 ht0 hx]
  show t0 + n ^ 4 * x - x * n ^ 4 + v * n ^ 4 = t0 + n ^ 4 * v
  rw [Nat.mul_comm x, Nat.mul_comm v, Nat.add_sub_cancel]

theorem lt5 {n t0 v : Nat} (ht0 : t0 < n ^ 4) (hv : v < n) : t0 + n ^ 4 * v < n ^ 5 := by
  have : n ^ 5 = n ^ 4 * n := by ring
  rw [this]
  calc t0 + n ^ 4 * v < n ^ 4 + n ^ 4 * v := by omega
    _ = n ^ 4 * (v + 1) := by ring
    _ ≤ n ^ 4 * n := Nat.mul_le_mul_left _ hv

theorem decomp {n t : Nat} (ht : t < n ^ 5) : ∃ t0 x, t0 < n ^ 4 ∧ x < n ∧ t = t0 + n ^ 4 * x := by
  have h0 : 0 < n ^ 4 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact Nat.pow_pos h
  refine ⟨t % n ^ 4, t / n ^ 4, Nat.mod_lt _ h0, ?_, (Nat.mod_add_div _ _).symm⟩
  rw [Nat.div_lt_iff_lt_mul h0]
  have : n ^ 5 = n * n ^ 4 := by ring
  rw [← this]; exact ht

theorem B_main (n m k t : Nat) (ht : t < n ^ 5) :
    (Nat.testBit (getRel (iter n 5 m TB (k + 1) (TB.map fun _ => 0)) 9) t = true ↔
      (dig n t 1 = dig n t 3 ∧ dig n t 2 = dig n t 4 + 1)) := by
  rw [iter_succR, roundB, tb_maskOf]
  obtain ⟨t0, x, ht0, hx, rfl⟩ := decomp ht
  have h0 : 0 < n := by omega
  have e1 : dig n (t0 + n ^ 4 * x) 1 = dig n t0 1 := by
    rw [show n ^ 4 * x = n ^ (1 - 1) * (n * (n ^ 3 * x)) by ring]; exact digL h0
  have e2 : dig n (t0 + n ^ 4 * x) 2 = dig n t0 2 := by
    rw [show n ^ 4 * x = n ^ (2 - 1) * (n * (n ^ 2 * x)) by ring]; exact digL h0
  have e3 : dig n (t0 + n ^ 4 * x) 3 = dig n t0 3 := by
    rw [show n ^ 4 * x = n ^ (3 - 1) * (n * (n * x)) by ring]; exact digL h0
  have e4 : dig n (t0 + n ^ 4 * x) 4 = dig n t0 4 := by
    rw [show n ^ 4 * x = n ^ (4 - 1) * (n * x) by ring]; exact digL h0
  have ex : ((List.range n).any fun v => (maskOf (n ^ 5) (pB4 n)).testBit (setDig n (t0 + n ^ 4 * x) 5 v)) = true ↔
      ∃ v, v < n ∧ dig n t0 4 < v ∧ v < dig n t0 2 := by
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [setDig5 ht0 hx, tb_maskOf] at h
      simp only [pB4, Bool.and_eq_true, decide_eq_true_eq] at h
      have f2 : dig n (t0 + n ^ 4 * v) 2 = dig n t0 2 := by
        rw [show n ^ 4 * v = n ^ (2 - 1) * (n * (n ^ 2 * v)) by ring]; exact digL h0
      have f4 : dig n (t0 + n ^ 4 * v) 4 = dig n t0 4 := by
        rw [show n ^ 4 * v = n ^ (4 - 1) * (n * v) by ring]; exact digL h0
      rw [dig5 ht0 hv, f2, f4] at h
      exact ⟨v, hv, h.2.2, h.2.1⟩
    · rintro ⟨v, hv, h1, h2⟩
      refine ⟨v, hv, ?_⟩
      rw [setDig5 ht0 hx, tb_maskOf]
      have f2 : dig n (t0 + n ^ 4 * v) 2 = dig n t0 2 := by
        rw [show n ^ 4 * v = n ^ (2 - 1) * (n * (n ^ 2 * v)) by ring]; exact digL h0
      have f4 : dig n (t0 + n ^ 4 * v) 4 = dig n t0 4 := by
        rw [show n ^ 4 * v = n ^ (4 - 1) * (n * v) by ring]; exact digL h0
      simp only [pB4, Bool.and_eq_true, decide_eq_true_eq]
      rw [dig5 ht0 hv, f2, f4]
      exact ⟨lt5 ht0 hv, h2, h1⟩
  have h2lt : dig n t0 2 < n := Nat.mod_lt _ h0
  have hlt := lt5 ht0 hx
  simp only [pB, hlt, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', e1, e2, e3, e4]
  rw [Bool.eq_false_iff, ne_eq, ex]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    by_contra hc
    exact h3 ⟨dig n t0 4 + 1, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by omega, ?_⟩
    rintro ⟨v, _, h3, h4⟩
    omega


theorem step {n m : Nat} {Q : Nat → Pr} {cur : List Pr} {rl : Rule} {rest : List Rule} {R : List Pr} {P : Pr}
    (h : semR n m Q cur rl = P) (h2 : semRound n m Q rest (cur ++ [P]) = R) : semRound n m Q (rl :: rest) cur = R := by
  subst h; exact h2

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 3 m rl (k + 1) s = UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := iter_succR n 3 m rl

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

def QU (U : Nat → Bool) : Nat → Pr := fun _ x _ _ => U x

def a1 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 2 x y z)
def a2 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a1 n m Q x y z)
def a3 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 2 x y z)
def a4 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a3 n m Q x y z)
def a5 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a2 n m Q x y z && a4 n m Q x y z
def a6 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 3 x y z)
def a7 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a6 n m Q x y z)
def a8 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 3 x y z)
def a9 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a8 n m Q x y z)
def a10 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a7 n m Q x y z && a9 n m Q x y z
def a11 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 2 x y z) (sel 3 x y z)
def a12 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a5 n m Q x y z && a10 n m Q x y z
def a13 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a11 n m Q x y z && a12 n m Q x y z
def a14 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (a13 n m Q)
def a15 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (a14 n m Q)
def a16 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a15 n m Q x y z)
def a17 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => decide (sel 2 x y z < sel 1 x y z)
def a18 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 2 x y z == sel 1 x y z)
def a19 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a18 n m Q x y z)
def a20 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 2 x y z) (sel 1 x y z)
def a21 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a20 n m Q x y z)
def a22 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a19 n m Q x y z && a21 n m Q x y z
def a23 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 2 x y z == sel 3 x y z)
def a24 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a23 n m Q x y z)
def a25 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a11 n m Q x y z)
def a26 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a24 n m Q x y z && a25 n m Q x y z
def a27 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a22 n m Q x y z && a26 n m Q x y z
def a28 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a8 n m Q x y z && a27 n m Q x y z
def a29 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (a28 n m Q)
def a30 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (a29 n m Q)
def a31 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a30 n m Q x y z)
def a32 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a17 n m Q x y z && a31 n m Q x y z
def a33 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (a32 n m Q)
def a34 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(a33 n m Q x y z)
def a35 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => a16 n m Q x y z && a34 n m Q x y z
def SA (n m : Nat) (Q : Nat → Pr) : List Pr := [a1 n m Q, a2 n m Q, a3 n m Q, a4 n m Q, a5 n m Q, a6 n m Q, a7 n m Q, a8 n m Q, a9 n m Q, a10 n m Q, a11 n m Q, a12 n m Q, a13 n m Q, a14 n m Q, a15 n m Q, a16 n m Q, a17 n m Q, a18 n m Q, a19 n m Q, a20 n m Q, a21 n m Q, a22 n m Q, a23 n m Q, a24 n m Q, a25 n m Q, a26 n m Q, a27 n m Q, a28 n m Q, a29 n m Q, a30 n m Q, a31 n m Q, a32 n m Q, a33 n m Q, a34 n m Q, a35 n m Q]
def TA : List Rule := [Rule.eq 1 2, Rule.not 1, Rule.E 1 2, Rule.not 3, Rule.and 2 4, Rule.eq 1 3, Rule.not 6, Rule.E 1 3, Rule.not 8, Rule.and 7 9, Rule.E 2 3, Rule.and 5 10, Rule.and 11 12, Rule.ex 3 13, Rule.ex 2 14, Rule.not 15, Rule.lt 2 1, Rule.eq 2 1, Rule.not 18, Rule.E 2 1, Rule.not 20, Rule.and 19 21, Rule.eq 2 3, Rule.not 23, Rule.not 11, Rule.and 24 25, Rule.and 22 26, Rule.and 8 27, Rule.ex 3 28, Rule.ex 1 29, Rule.not 30, Rule.and 17 31, Rule.ex 2 32, Rule.not 33, Rule.and 16 34]

theorem SA_eq (n m : Nat) (Q : Nat → Pr) : semRound n m Q TA [] = SA n m Q := by
  unfold TA
  refine step (P := a1 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a2 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a3 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a4 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a5 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a6 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a7 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a8 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a9 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a10 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a11 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a12 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a13 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a14 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a15 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a16 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a17 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a18 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a19 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a20 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a21 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a22 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a23 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a24 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a25 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a26 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a27 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a28 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a29 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a30 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a31 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a32 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a33 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a34 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := a35 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  rfl

theorem TA_good : ∀ rl ∈ TA, good rl = true := by decide

def PP (n m x : Nat) : Prop := ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
  adj m x u = false → adj m x v = false → adj m u v = false

theorem al16 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) : a16 n m Q x y z = true ↔ PP n m x := by
  simp [a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, exv, sel, PP]
  constructor
  · intro h u v hu hv hux hvx hxu hxv
    cases hc : adj m u v
    · rfl
    · exfalso
      have h1 := h u hu v hv hc (fun e => hux e.symm) hxu (fun e => hvx e.symm)
      rw [hxv] at h1
      cases h1
  · intro h a ha b hb hab hxa hxa' hxb
    cases hc : adj m x b
    · have h1 := h a b ha hb (fun e => hxa e.symm) (fun e => hxb e.symm) hxa' hc
      rw [hab] at h1
      cases h1
    · rfl

theorem al31 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) : a31 n m Q x y z = true ↔ PP n m y := by
  simp [a31, a30, a29, a28, a27, a26, a25, a24, a23, a22, a21, a20, a19, a18, a11, a8, exv, sel, PP]
  constructor
  · intro h u v hu hv hux hvx hxu hxv
    cases hc : adj m u v
    · rfl
    · exfalso
      have h1 := h u hu v hv hc (fun e => hux e.symm) hxu (fun e => hvx e.symm)
      rw [hxv] at h1
      cases h1
  · intro h a ha b hb hab hxa hxa' hxb
    cases hc : adj m y b
    · have h1 := h a b ha hb (fun e => hxa e.symm) (fun e => hxb e.symm) hxa' hc
      rw [hab] at h1
      cases h1
    · rfl

theorem al35 (n m : Nat) (Q : Nat → Pr) (x y z : Nat) (hx : x < n) :
    a35 n m Q x y z = true ↔ PP n m x ∧ ∀ u : ℕ, u < x → ¬ PP n m u := by
  simp only [a35, a34, a33, a32, a17, exv, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range]
  simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range]
  simp only [sel, show ¬ (2 : Nat) = 1 by omega, ite_false, ite_true, if_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, al16, al31]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u hu hp => h2 ⟨u, by omega, hu, hp⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨u, _, hu, hp⟩ => h2 u hu hp⟩

theorem round_SA (n m : Nat) (s : List Nat) :
    UniformTemplate.round n 3 m TA s = (SA n m (fun _ => ff)).map (mk n) := by
  rw [← SA_eq]
  exact round_mk n m s _ TA [] TA_good (fun i h => by simp [TA] at h)

theorem mainA (n m k t : Nat) (ht : t < n ^ 3) :
    Nat.testBit (getRel (iter n 3 m TA (k + 1) (TA.map fun _ => 0)) 35) t = true ↔
      PP n m (dig n t 1) ∧ ∀ u : ℕ, u < dig n t 1 → ¬ PP n m u := by
  rw [iter_succ', round_SA, getRel_map]
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx]
  change (mk n (a35 n m _)).testBit _ = true ↔ _
  rw [tb_mk_enc _ hx hy hz, al35 n m _ x y z hx]

def c1 (n m : Nat) (Q : Nat → Pr) : Pr := Q 26
def c2 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 2 x y z)
def c3 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c1 n m Q x y z && c2 n m Q x y z
def c4 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (c3 n m Q)
def c5 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 3 x y z)
def c6 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c1 n m Q x y z && c5 n m Q x y z
def c7 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (c6 n m Q)
def c8 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(c1 n m Q x y z)
def c9 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 2 x y z)
def c10 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 3 x y z)
def c11 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(c4 n m Q x y z)
def c12 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(c7 n m Q x y z)
def c13 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 2 x y z == sel 3 x y z)
def c14 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(c13 n m Q x y z)
def c15 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 2 x y z) (sel 3 x y z)
def c16 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(c15 n m Q x y z)
def c17 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c14 n m Q x y z && c16 n m Q x y z
def c18 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c9 n m Q x y z && c10 n m Q x y z
def c19 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c11 n m Q x y z && c18 n m Q x y z
def c20 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c12 n m Q x y z && c19 n m Q x y z
def c21 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c17 n m Q x y z && c20 n m Q x y z
def c22 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (c21 n m Q)
def c23 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (c22 n m Q)
def c24 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(c23 n m Q x y z)
def c25 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c8 n m Q x y z && c24 n m Q x y z
def c26 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => c1 n m Q x y z || c25 n m Q x y z
def SC (n m : Nat) (Q : Nat → Pr) : List Pr := [c1 n m Q, c2 n m Q, c3 n m Q, c4 n m Q, c5 n m Q, c6 n m Q, c7 n m Q, c8 n m Q, c9 n m Q, c10 n m Q, c11 n m Q, c12 n m Q, c13 n m Q, c14 n m Q, c15 n m Q, c16 n m Q, c17 n m Q, c18 n m Q, c19 n m Q, c20 n m Q, c21 n m Q, c22 n m Q, c23 n m Q, c24 n m Q, c25 n m Q, c26 n m Q]
def TC : List Rule := [Rule.prev 26, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3, Rule.and 1 5, Rule.ex 1 6, Rule.not 1, Rule.E 1 2, Rule.E 1 3, Rule.not 4, Rule.not 7, Rule.eq 2 3, Rule.not 13, Rule.E 2 3, Rule.not 15, Rule.and 14 16, Rule.and 9 10, Rule.and 11 18, Rule.and 12 19, Rule.and 17 20, Rule.ex 3 21, Rule.ex 2 22, Rule.not 23, Rule.and 8 24, Rule.or 1 25]

theorem SC_eq (n m : Nat) (Q : Nat → Pr) : semRound n m Q TC [] = SC n m Q := by
  unfold TC
  refine step (P := c1 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c2 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c3 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c4 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c5 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c6 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c7 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c8 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c9 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c10 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c11 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c12 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c13 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c14 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c15 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c16 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c17 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c18 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c19 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c20 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c21 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c22 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c23 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c24 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c25 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := c26 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  rfl

theorem TC_good : ∀ rl ∈ TC, good rl = true := by decide

def W (n m j : Nat) : Nat := getRel (iter n 3 m TC j (TC.map fun _ => 0)) 26

theorem round_SC (n m : Nat) (U : Nat → Bool) (s : List Nat)
    (h : getRel s 26 = mk n (fun x _ _ => U x)) :
    UniformTemplate.round n 3 m TC s = (SC n m (QU U)).map (mk n) := by
  rw [← SC_eq]
  refine round_mk n m s (QU U) TC [] TC_good (fun i hi => ?_)
  have hi' : i = 26 := by simp [TC] at hi; exact hi
  subst hi'
  exact h

theorem stepC (n m k : Nat) (U : Nat → Bool) (h : W n m k = mk n (fun x _ _ => U x)) :
    W n m (k + 1) = mk n (fun x _ _ => c26 n m (QU U) x 0 0) := by
  unfold W
  rw [iter_succ', round_SC n m U _ h, getRel_map]
  change mk n (c26 n m (QU U)) = _
  unfold mk; apply maskOf_ext; intro t _
  rfl

theorem invC (n m : Nat) : ∀ k, ∃ U : Nat → Bool, W n m k = mk n (fun x _ _ => U x) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => false, by show 0 = _; exact (maskOf_false _).symm⟩
  | succ k ih =>
    obtain ⟨U, hU⟩ := ih
    exact ⟨_, stepC n m k U hU⟩

theorem monoC (n m k t : Nat) : (W n m k).testBit t = true → (W n m (k + 1)).testBit t = true := by
  obtain ⟨U, hU⟩ := invC n m k
  rw [stepC n m k U hU, hU]
  unfold mk
  rw [tb_maskOf, tb_maskOf]
  simp only [Bool.and_eq_true]
  rintro ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  show (U (dig n t 1) || c25 n m (QU U) (dig n t 1) 0 0) = true
  rw [h2]; rfl

theorem detC (n m i j : Nat) (h : W n m i = W n m j) : W n m (i + 1) = W n m (j + 1) := by
  obtain ⟨U, hU⟩ := invC n m i
  rw [stepC n m i U hU, stepC n m j U (by rw [← h]; exact hU)]

theorem tbU {n : Nat} (U : Nat → Bool) (hn : 0 < n) (a : Nat) (ha : a < n) :
    (mk n (fun x _ _ => U x)).testBit a = U a := by
  have h1 := tb_mk_enc (fun x _ _ => U x) ha hn hn
  have h2 : enc n a 0 0 = a := by simp [enc]
  rw [h2] at h1
  exact h1

def cnt (n m j : Nat) : Nat := ((Finset.range n).filter (fun x => (W n m j).testBit x = true)).card

theorem strictC (n m j : Nat) (hn : 0 < n) (h : W n m (j + 1) ≠ W n m j) : cnt n m j < cnt n m (j + 1) := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨U, hU⟩ := invC n m j
    have hV := stepC n m j U hU
    by_contra hc
    push_neg at hc
    apply h
    rw [hV, hU]
    unfold mk; apply maskOf_ext; intro t ht
    have hx : dig n t 1 < n := Nat.mod_lt _ hn
    show c26 n m (QU U) (dig n t 1) 0 0 = U (dig n t 1)
    have hm := monoC n m j (dig n t 1)
    have hc1 := hc (dig n t 1)
    simp only [Finset.mem_filter, Finset.mem_range] at hc1
    rw [hV, hU, tbU _ hn _ hx, tbU _ hn _ hx] at hm hc1
    cases h1 : U (dig n t 1) <;> cases h2 : c26 n m (QU U) (dig n t 1) 0 0 <;> simp_all
  · intro x
    simp only [Finset.mem_filter, Finset.mem_range]
    rintro ⟨h1, h2⟩
    exact ⟨h1, monoC n m j x h2⟩

theorem cnt_le (n m j : Nat) : cnt n m j ≤ n := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem growC (n m : Nat) (hn : 0 < n) : ∀ j, W n m (j + 1) = W n m j ∨ j + 1 ≤ cnt n m (j + 1) := by
  intro j
  induction j with
  | zero =>
    by_cases h : W n m 1 = W n m 0
    · exact Or.inl h
    · right; have := strictC n m 0 hn h; omega
  | succ j ih =>
    by_cases h : W n m (j + 2) = W n m (j + 1)
    · exact Or.inl h
    · right
      rcases ih with h' | h'
      · exact absurd (detC n m (j + 1) j h') h
      · have := strictC n m (j + 1) hn h; omega

theorem stabC (n m : Nat) (hn : 0 < n) : ∀ k, n ≤ k → W n m k = W n m n := by
  have f : W n m (n + 1) = W n m n := (growC n m hn n).resolve_right (by have := cnt_le n m (n + 1); omega)
  have g : ∀ k, n ≤ k → W n m (k + 1) = W n m k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact f
    | succ k hk ih => exact detC n m (k + 1) k ih
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [g k hk, ih]

theorem mainC (n m k : Nat) (hn : 1 ≤ n) :
    (∀ t : ℕ, Nat.testBit (W n m k) t = true → Nat.testBit (W n m (k + 1)) t = true) ∧
    (n ≤ k → W n m k = W n m n) :=
  ⟨monoC n m k, stabC n m (by omega) k⟩

def d1 (n m : Nat) (Q : Nat → Pr) : Pr := Q 25
def d2 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 2 x y z)
def d3 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d1 n m Q x y z && d2 n m Q x y z
def d4 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (d3 n m Q)
def d5 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => (sel 1 x y z == sel 3 x y z)
def d6 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d1 n m Q x y z && d5 n m Q x y z
def d7 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 1 (d6 n m Q)
def d8 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 2 x y z)
def d9 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(d4 n m Q x y z)
def d10 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => decide (sel 3 x y z < sel 2 x y z)
def d11 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => adj m (sel 1 x y z) (sel 3 x y z)
def d12 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(d7 n m Q x y z)
def d13 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => decide (sel 2 x y z < sel 3 x y z)
def d14 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d8 n m Q x y z && d13 n m Q x y z
def d15 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d9 n m Q x y z && d14 n m Q x y z
def d16 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (d15 n m Q)
def d17 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d10 n m Q x y z && d11 n m Q x y z
def d18 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d12 n m Q x y z && d17 n m Q x y z
def d19 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d16 n m Q x y z && d18 n m Q x y z
def d20 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 3 (d19 n m Q)
def d21 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d8 n m Q x y z && d9 n m Q x y z
def d22 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d20 n m Q x y z && d21 n m Q x y z
def d23 (n m : Nat) (Q : Nat → Pr) : Pr := exv n 2 (d22 n m Q)
def d24 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => !(d23 n m Q x y z)
def d25 (n m : Nat) (Q : Nat → Pr) : Pr := fun x y z => d1 n m Q x y z || d24 n m Q x y z
def SD (n m : Nat) (Q : Nat → Pr) : List Pr := [d1 n m Q, d2 n m Q, d3 n m Q, d4 n m Q, d5 n m Q, d6 n m Q, d7 n m Q, d8 n m Q, d9 n m Q, d10 n m Q, d11 n m Q, d12 n m Q, d13 n m Q, d14 n m Q, d15 n m Q, d16 n m Q, d17 n m Q, d18 n m Q, d19 n m Q, d20 n m Q, d21 n m Q, d22 n m Q, d23 n m Q, d24 n m Q, d25 n m Q]
def TD : List Rule := [Rule.prev 25, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3, Rule.and 1 5, Rule.ex 1 6, Rule.E 1 2, Rule.not 4, Rule.lt 3 2, Rule.E 1 3, Rule.not 7, Rule.lt 2 3, Rule.and 8 13, Rule.and 9 14, Rule.ex 2 15, Rule.and 10 11, Rule.and 12 17, Rule.and 16 18, Rule.ex 3 19, Rule.and 8 9, Rule.and 20 21, Rule.ex 2 22, Rule.not 23, Rule.or 1 24]

theorem SD_eq (n m : Nat) (Q : Nat → Pr) : semRound n m Q TD [] = SD n m Q := by
  unfold TD
  refine step (P := d1 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d2 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d3 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d4 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d5 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d6 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d7 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d8 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d9 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d10 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d11 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d12 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d13 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d14 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d15 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d16 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d17 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d18 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d19 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d20 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d21 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d22 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d23 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d24 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  refine step (P := d25 n m Q) (by rfl) ?_
  simp only [List.cons_append, List.nil_append]
  rfl

theorem TD_good : ∀ rl ∈ TD, good rl = true := by decide

theorem duni0 (n m : Nat) (U : Nat → Bool) (x y z : Nat) :
    d25 n m (QU U) x y z = d25 n m (QU U) x 0 0 := by
  rfl

def DV (n m : Nat) (U : Nat → Bool) (x : Nat) : Bool := d25 n m (QU U) x 0 0

theorem duni (n m : Nat) (U : Nat → Bool) (x y z : Nat) :
    d25 n m (QU U) x y z = DV n m U x := duni0 n m U x y z

theorem round_SD (n m : Nat) (U : Nat → Bool) (s : List Nat)
    (h : getRel s 25 = mk n (fun x _ _ => U x)) :
    UniformTemplate.round n 3 m TD s = (SD n m (QU U)).map (mk n) := by
  rw [← SD_eq]
  refine round_mk n m s (QU U) TD [] TD_good (fun i hi => ?_)
  have hi' : i = 25 := by simp [TD] at hi; exact hi
  subst hi'
  exact h

theorem invD (n m : Nat) : ∀ k, ∃ U : Nat → Bool,
    getRel (iter n 3 m TD k (TD.map fun _ => 0)) 25 = mk n (fun x _ _ => U x) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => false, by show 0 = _; exact (maskOf_false _).symm⟩
  | succ k ih =>
    obtain ⟨U, hU⟩ := ih
    rw [iter_succ', round_SD n m U _ hU, getRel_map]
    refine ⟨DV n m U, ?_⟩
    change mk n (d25 n m (QU U)) = _
    unfold mk; apply maskOf_ext; intro t _
    exact duni n m U _ _ _

theorem dl25 (n m : Nat) (U : Nat → Bool) (x y z : Nat) :
    d25 n m (QU U) x y z = true ↔ U x = true ∨ ¬ ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
      adj m x a = true ∧ adj m x b = true ∧ adj m x c = true ∧
      U a = false ∧ U b = false ∧ U c = false := by
  simp [d25, d24, d23, d22, d21, d20, d19, d18, d17, d16, d15, d14, d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, exv, sel, QU]
  refine or_congr Iff.rfl ⟨fun h a b c hcb hba han hxa hxb hxc hUa hUb => ?_, fun h a ha b hb c hc hcU hxc hcb hbU hba hxb hxa => ?_⟩
  · by_contra hc
    have h1 := h a han b (by omega) c (by omega) (fun w _ hw e => hc (e ▸ hw)) hxc hcb
      (fun w _ hw e => by subst e; rw [hUb] at hw; cases hw) hba hxb hxa
    rw [hUa] at h1
    cases h1.2
  · refine ⟨ha, ?_⟩
    by_contra haU
    have hUa : U a = false := by simpa using haU
    have hUb : U b = false := by
      cases hb' : U b
      · rfl
      · exact absurd rfl (hbU b hb hb')
    have h1 := h a b c hcb hba ha hxa hxb hxc hUa hUb
    exact hcU c hc h1 rfl

theorem mainD (n m k : Nat) (t : Nat) (ht : t < n ^ 3) :
    (Nat.testBit (getRel (iter n 3 m TD (k + 1) (TD.map fun _ => 0)) 25) t = true ↔
      (Nat.testBit (getRel (iter n 3 m TD k (TD.map fun _ => 0)) 25) t = true ∨
        ¬ ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
          adj m (dig n t 1) a = true ∧ adj m (dig n t 1) b = true ∧ adj m (dig n t 1) c = true ∧
          Nat.testBit (getRel (iter n 3 m TD k (TD.map fun _ => 0)) 25) a = false ∧
          Nat.testBit (getRel (iter n 3 m TD k (TD.map fun _ => 0)) 25) b = false ∧
          Nat.testBit (getRel (iter n 3 m TD k (TD.map fun _ => 0)) 25) c = false)) := by
  obtain ⟨U, hU⟩ := invD n m k
  rw [iter_succ', round_SD n m U _ hU, getRel_map, hU]
  change (mk n (d25 n m (QU U))).testBit t = true ↔ _
  have hb : ∀ a, a < n → (mk n (fun x _ _ => U x)).testBit a = U a := by
    intro a ha
    have h1 := tb_mk_enc (fun x _ _ => U x) ha (show 0 < n by omega) (show 0 < n by omega)
    have h2 : enc n a 0 0 = a := by simp [enc]
    rw [h2] at h1
    exact h1
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [tb_mk_enc _ hx hy hz, tb_mk_enc _ hx hy hz, dig_enc1 hx, dl25]
  have e : (∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
      adj m x a = true ∧ adj m x b = true ∧ adj m x c = true ∧
      (mk n (fun x _ _ => U x)).testBit a = false ∧ (mk n (fun x _ _ => U x)).testBit b = false ∧
      (mk n (fun x _ _ => U x)).testBit c = false) ↔ (∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
      adj m x a = true ∧ adj m x b = true ∧ adj m x c = true ∧
      U a = false ∧ U b = false ∧ U c = false) := by
    constructor
    · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨a, b, c, h1, h2, h3, h4, h5, h6, (hb a h3) ▸ h7, (hb b (by omega)) ▸ h8, (hb c (by omega)) ▸ h9⟩
    · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨a, b, c, h1, h2, h3, h4, h5, h6, (hb a h3).symm ▸ h7, (hb b (by omega)).symm ▸ h8, (hb c (by omega)).symm ▸ h9⟩
  exact or_congr Iff.rfl (not_congr e.symm)


end PEqualNP.Outside.L_lib_25389

theorem PEqualNP.Outside.L_lib_25389 : (
  (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
      PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 35) t = true ↔
        P (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ P u)) ∧ (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.lt 5 2, PEqualNP.UniformTemplate.Rule.lt 4 5, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.lt 4 2, PEqualNP.UniformTemplate.Rule.ex 5 4, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.and 5 7, PEqualNP.UniformTemplate.Rule.and 1 8]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 5 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 5 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 9) t = true ↔ (PEqualNP.UniformTemplate.dig n t 1 = PEqualNP.UniformTemplate.dig n t 3 ∧ PEqualNP.UniformTemplate.dig n t 2 = PEqualNP.UniformTemplate.dig n t 4 + 1))) ∧ (∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25]
    let w : ℕ → ℕ := fun j => PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T j (T.map fun _ => 0)) 26
    (∀ t : ℕ, Nat.testBit (w k) t = true → Nat.testBit (w (k + 1)) t = true) ∧
    (n ≤ k → w k = w n)) ∧ (∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.and 9 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.and 12 17, PEqualNP.UniformTemplate.Rule.and 16 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 8 9, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.or 1 24]
    let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let s2 : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T (k + 1) (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s2 25) t = true ↔
        (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 25) t = true ∨
          ¬ ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
            PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) a = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) b = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) c = true ∧
            Nat.testBit (PEqualNP.UniformTemplate.getRel s1 25) a = false ∧ Nat.testBit (PEqualNP.UniformTemplate.getRel s1 25) b = false ∧ Nat.testBit (PEqualNP.UniformTemplate.getRel s1 25) c = false)))
  ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m k hn hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    intro T s P t ht
    exact PEqualNP.Outside.L_lib_25389.mainA n m k t ht
  · intro n m k hn hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    intro T s t ht
    exact PEqualNP.Outside.L_lib_25389.B_main n m k t ht
  · intro n m k hn T w
    exact PEqualNP.Outside.L_lib_25389.mainC n m k hn
  · intro n m k hn T s1 s2 t ht
    exact PEqualNP.Outside.L_lib_25389.mainD n m k t ht

