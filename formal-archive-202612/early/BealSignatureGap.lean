import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# An exponent gap for Beal counterexamples

`aboveGap` lists the sorted reduced signatures with reciprocal sum strictly
above 71/105. The arithmetic classification and the size implications below
do not assume any Diophantine classification from the literature.
-/

namespace BealSignatureGap

def reduced (p : ℕ) : Prop := p = 4 ∨ (p.Prime ∧ 2 < p)

/-- Every exponent in Beal's statement can be reduced without changing its term. -/
theorem reduced_dvd {n : ℕ} (hn : 2 < n) : ∃ p, reduced p ∧ p ∣ n := by
  by_cases h4 : 4 ∣ n
  · exact ⟨4, Or.inl rfl, h4⟩
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hne : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, rfl⟩ := hd
      exact h4 ⟨k, by omega⟩
    exact ⟨p, Or.inr ⟨hp, lt_of_le_of_ne hp.two_le (Ne.symm hne)⟩,
      hd.trans (dvd_mul_left m 2)⟩
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Or.inr ⟨hp, lt_of_le_of_ne hp.two_le (fun h => h2 (h.symm ▸ hd))⟩, hd⟩

def reciprocalSum (p q r : ℕ) : ℚ := 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)

theorem reciprocalSum_le_of_divisors {p q r x y z : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hpx : p ∣ x) (hqy : q ∣ y) (hrz : r ∣ z) :
    reciprocalSum x y z ≤ reciprocalSum p q r := by
  have term {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
      1 / (b : ℚ) ≤ 1 / (a : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast Nat.le_of_dvd hb hd)
  exact add_le_add (add_le_add (term hp hx hpx) (term hq hy hqy)) (term hr hz hrz)

def aboveGap (p q r : ℕ) : Prop :=
  (p = 3 ∧ q = 3 ∧ r < 105) ∨
  (p = 3 ∧ q = 4 ∧ (r = 4 ∨ r = 5 ∨ r = 7)) ∨
  (p = 3 ∧ q = 5 ∧ r = 5) ∨
  (p = 4 ∧ q = 4 ∧ (r = 4 ∨ r = 5))

/-- The absolute nonzero square-coordinate candidates when the other two
coordinates are nonzero in Poonen–Schaefer–Stoll (2,3,7), Theorem 1.1. -/
theorem no_square_in_237_list (b : ℕ) :
    b ^ 2 ∉ ([3, 71, 2213459, 15312283, 21063928] : List ℕ) := by
  intro hb
  have between {n k : ℕ} (lo : k ^ 2 < n) (hi : n < (k + 1) ^ 2) : b ^ 2 ≠ n := by
    intro e
    have hk : k = Nat.sqrt n := Nat.eq_sqrt'.mpr ⟨lo.le, hi⟩
    have hkb : k = b := by rw [← e, Nat.sqrt_eq'] at hk; exact hk
    exact lo.ne (by simpa only [hkb] using e)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h | h | h
  · exact between (k := 1) (by decide) (by decide) h
  · exact between (k := 8) (by decide) (by decide) h
  · exact between (k := 1487) (by decide) (by decide) h
  · exact between (k := 3913) (by decide) (by decide) h
  · exact between (k := 4589) (by decide) (by decide) h

private theorem small_or_large {n : ℕ} (h : reduced n) :
    n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ 11 ≤ n := by
  rcases h with rfl | ⟨hp, hn⟩
  · decide
  by_cases hb : 11 ≤ n
  · omega
  have h6 : n ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
  have h8 : n ≠ 8 := fun e => (by decide : ¬ Nat.Prime 8) (e ▸ hp)
  have h9 : n ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hp)
  have h10 : n ≠ 10 := fun e => (by decide : ¬ Nat.Prime 10) (e ▸ hp)
  omega

private theorem gap_of_lower_bounds {p q r i j k : ℕ} {bound : ℚ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hp : i ≤ p) (hq : j ≤ q) (hr : k ≤ r)
    (h : reciprocalSum i j k ≤ bound) : reciprocalSum p q r ≤ bound := by
  have rev {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : 1 / (b : ℚ) ≤ 1 / (a : ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
  exact le_trans (add_le_add (add_le_add (rev hi hp) (rev hj hq)) (rev hk hr)) h

/-- Sharp numerical classification; `3,5,7` is an equality case. -/
theorem classify {p q r : ℕ} (hp : reduced p) (hq : reduced q) (hr : reduced r)
    (hpq : p ≤ q) (hqr : q ≤ r) :
    71 / 105 < reciprocalSum p q r ↔ aboveGap p q r := by
  have minimum {n : ℕ} : reduced n → 3 ≤ n := by rintro (rfl | ⟨_, h⟩) <;> omega
  have p3 := minimum hp
  have q3 := minimum hq
  have r3 := minimum hr
  have six : ¬ reduced 6 := by unfold reduced; decide
  constructor
  · intro high
    by_contra outside
    unfold aboveGap at outside
    apply (not_le_of_gt high)
    by_cases h : 5 ≤ p
    · exact gap_of_lower_bounds (i := 5) (j := 5) (k := 5) (by decide) (by decide) (by decide)
        h (by omega) (by omega) (by norm_num [reciprocalSum])
    by_cases h4 : p = 4
    · by_cases hq5 : 5 ≤ q
      · exact gap_of_lower_bounds (i := 4) (j := 5) (k := 5) (by decide) (by decide) (by decide)
          (by omega) hq5 (by omega) (by norm_num [reciprocalSum])
      · have eqQ : q = 4 := by omega
        have notSmall : ¬ (r = 4 ∨ r = 5) := fun h => outside (Or.inr (Or.inr (Or.inr ⟨h4, eqQ, h⟩)))
        have ne6 : r ≠ 6 := fun e => six (e ▸ hr)
        exact gap_of_lower_bounds (i := 4) (j := 4) (k := 7) (by decide) (by decide) (by decide)
          (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
    have eqP : p = 3 := by omega
    by_cases hq7 : 7 ≤ q
    · exact gap_of_lower_bounds (i := 3) (j := 7) (k := 7) (by decide) (by decide) (by decide)
        (by omega) hq7 (by omega) (by norm_num [reciprocalSum])
    by_cases hq5 : q = 5
    · have ne5 : r ≠ 5 := fun e => outside (Or.inr (Or.inr (Or.inl ⟨eqP, hq5, e⟩)))
      have ne6 : r ≠ 6 := fun e => six (e ▸ hr)
      exact gap_of_lower_bounds (i := 3) (j := 5) (k := 7) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
    by_cases hq4 : q = 4
    · have notSmall : ¬ (r = 4 ∨ r = 5 ∨ r = 7) := fun h => outside (Or.inr (Or.inl ⟨eqP, hq4, h⟩))
      have hr11 : 11 ≤ r := by have := small_or_large hr; omega
      exact gap_of_lower_bounds (i := 3) (j := 4) (k := 11) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
    · have ne6 : q ≠ 6 := fun e => six (e ▸ hq)
      have eqQ : q = 3 := by omega
      have hR : 105 ≤ r := Nat.le_of_not_gt (fun h => outside (Or.inl ⟨eqP, eqQ, h⟩))
      exact gap_of_lower_bounds (i := 3) (j := 3) (k := 105) (by decide) (by decide) (by decide)
        p3 q3 hR (by norm_num [reciprocalSum])
  · rintro (⟨rfl, rfl, ht⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h⟩)
    · have hpos : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
      have ht' : (r : ℚ) < 105 := by exact_mod_cast ht
      unfold reciprocalSum
      norm_num only [Nat.cast_ofNat] at *
      field_simp
      linarith
    · rcases h with rfl | rfl | rfl <;> norm_num [reciprocalSum]
    · norm_num [reciprocalSum]
    · rcases h with rfl | rfl <;> norm_num [reciprocalSum]

/-- Beyond the previously classified signatures, exactly three cases exceed
`103/156`. The first is an infinite family. No height cutoff is involved. -/
theorem next_gap {p q r : ℕ} (hp : reduced p) (hq : reduced q) (hr : reduced r)
    (hpq : p ≤ q) (hqr : q ≤ r) (outside : ¬ aboveGap p q r) :
    103 / 156 < reciprocalSum p q r ↔
      (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4 ∧ r = 11) ∨ (p = 3 ∧ q = 5 ∧ r = 7) := by
  constructor
  · intro high
    by_contra other
    apply (not_le_of_gt high)
    unfold aboveGap at outside
    have sp := small_or_large hp
    have sq := small_or_large hq
    have sr := small_or_large hr
    by_cases p5 : 5 ≤ p
    · exact gap_of_lower_bounds (i := 5) (j := 5) (k := 5) (by decide) (by decide) (by decide)
        p5 (by omega) (by omega) (by norm_num [reciprocalSum])
    by_cases p4 : p = 4
    · by_cases q5 : 5 ≤ q
      · exact gap_of_lower_bounds (i := 4) (j := 5) (k := 5) (by decide) (by decide) (by decide)
          (by omega) q5 (by omega) (by norm_num [reciprocalSum])
      · exact gap_of_lower_bounds (i := 4) (j := 4) (k := 7) (by decide) (by decide) (by decide)
          (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
    have p3 : p = 3 := by omega
    by_cases q7 : 7 ≤ q
    · exact gap_of_lower_bounds (i := 3) (j := 7) (k := 7) (by decide) (by decide) (by decide)
        (by omega) q7 (by omega) (by norm_num [reciprocalSum])
    by_cases q5 : q = 5
    · exact gap_of_lower_bounds (i := 3) (j := 5) (k := 11) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
    have q4 : q = 4 := by omega
    have ne12 : r ≠ 12 := fun e => (by unfold reduced; decide : ¬ reduced 12) (e ▸ hr)
    exact gap_of_lower_bounds (i := 3) (j := 4) (k := 13) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · have rn : 0 < r := by have := small_or_large hr; omega
      have h : (0 : ℚ) < 1 / (r : ℚ) := one_div_pos.mpr (by exact_mod_cast rn)
      unfold reciprocalSum
      exact lt_trans (by norm_num : (103 / 156 : ℚ) < 1 / 3 + 1 / 3)
        (lt_add_of_pos_right _ h)
    all_goals norm_num [reciprocalSum]

/-- Combining the published/preprint exclusions requires no cutoff on
the third exponent. Each of the three external exclusions is explicit. -/
theorem gap_after_classifications {p q r : ℕ}
    (hp : reduced p) (hq : reduced q) (hr : reduced r) (hpq : p ≤ q) (hqr : q ≤ r)
    (prior : ¬ aboveGap p q r) (noCubes : ¬ (p = 3 ∧ q = 3))
    (no3411 : ¬ (p = 3 ∧ q = 4 ∧ r = 11))
    (no357 : ¬ (p = 3 ∧ q = 5 ∧ r = 7)) :
    reciprocalSum p q r ≤ 103 / 156 := by
  apply le_of_not_gt
  intro high
  rcases (next_gap hp hq hr hpq hqr prior).mp high with h | h | h
  · exact noCubes h
  · exact no3411 h
  · exact no357 h

/-- Below the previous cutoff only six sorted signatures have reciprocal
sum larger than that of `(3,5,11)`. Arbitrarily large exponents are included. -/
theorem gap_at_3511 {p q r : ℕ} (hp : reduced p) (hq : reduced q) (hr : reduced r)
    (pq : p ≤ q) (qr : q ≤ r) (upper : reciprocalSum p q r ≤ 103 / 156) :
    103 / 165 < reciprocalSum p q r ↔
      (p = 3 ∧ q = 4 ∧ (r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23)) ∨
      (p = 4 ∧ q = 4 ∧ r = 7) ∨ (p = 4 ∧ q = 5 ∧ r = 5) := by
  have ps := small_or_large hp
  have qs := small_or_large hq
  have rs := small_or_large hr
  have upperGap (i j k : ℕ) (pi : p ≤ i) (qj : q ≤ j) (rk : r ≤ k)
      (impossible : (103 / 156 : ℚ) < reciprocalSum i j k) : False := by
    exact (not_lt_of_ge (gap_of_lower_bounds (by omega : 0 < p) (by omega : 0 < q)
      (by omega : 0 < r) pi qj rk upper)) impossible
  constructor
  · intro h
    by_contra outside
    apply (not_le_of_gt h)
    by_cases p5 : 5 ≤ p
    · exact gap_of_lower_bounds (i:=5) (j:=5) (k:=5) (by decide) (by decide) (by decide)
        p5 (by omega) (by omega) (by norm_num [reciprocalSum])
    by_cases p4 : p = 4
    · by_cases q4 : q = 4
      · have u : 5 < r := by
          by_contra! hb
          exact upperGap 4 4 5 (by omega) (by omega) hb (by norm_num [reciprocalSum])
        exact gap_of_lower_bounds (i:=4) (j:=4) (k:=11) (by decide) (by decide) (by decide)
          (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
      · exact gap_of_lower_bounds (i:=4) (j:=5) (k:=7) (by decide) (by decide) (by decide)
          (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
    have p3 : p = 3 := by omega
    by_cases q7 : 7 ≤ q
    · exact gap_of_lower_bounds (i:=3) (j:=7) (k:=7) (by decide) (by decide) (by decide)
        (by omega) q7 (by omega) (by norm_num [reciprocalSum])
    by_cases q5 : q = 5
    · have u : 7 < r := by
        by_contra! hb
        exact upperGap 3 5 7 (by omega) (by omega) hb (by norm_num [reciprocalSum])
      exact gap_of_lower_bounds (i:=3) (j:=5) (k:=11) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
    have qn : q ≠ 3 := by
      rintro rfl
      have pos : (0 : ℚ) < 1 / (r : ℚ) := one_div_pos.mpr (by exact_mod_cast (by omega : 0 < r))
      subst p
      exact (not_lt_of_ge upper) (lt_trans (by norm_num : (103 / 156 : ℚ) < 1 / 3 + 1 / 3)
        (lt_add_of_pos_right _ pos))
    have q4 : q = 4 := by omega
    have lo : 13 ≤ r := by
      by_contra! hb
      exact upperGap 3 4 12 (by omega) (by omega) (by omega) (by norm_num [reciprocalSum])
    have r29 : 29 ≤ r := by
      by_contra! hb
      have ne : ¬ (r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23) := fun e => outside (Or.inl ⟨p3,q4,e⟩)
      have small : ∀ k : Fin 29, 13 ≤ k.val → reduced k.val →
          k.val = 13 ∨ k.val = 17 ∨ k.val = 19 ∨ k.val = 23 := by
        unfold reduced
        decide
      exact ne (small ⟨r, hb⟩ lo hr)
    exact gap_of_lower_bounds (i:=3) (j:=4) (k:=29) (by decide) (by decide) (by decide)
      (by omega) (by omega) r29 (by norm_num [reciprocalSum])
  · rintro (⟨rfl,rfl,h⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · rcases h with rfl | rfl | rfl | rfl <;> norm_num [reciprocalSum]
    all_goals norm_num [reciprocalSum]

/-- After removal of (3,4,13) and the four previously classified
intermediate signatures, (3,4,23) gives the sharp arithmetic cutoff. -/
theorem gap_at_3423 {p q r : ℕ} (hp : reduced p) (hq : reduced q) (hr : reduced r)
    (pq : p ≤ q) (qr : q ≤ r) (upper : reciprocalSum p q r ≤ 103 / 156)
    (no13 : ¬ (p=3 ∧ q=4 ∧ r=13))
    (no17 : ¬ (p=3 ∧ q=4 ∧ r=17)) (no19 : ¬ (p=3 ∧ q=4 ∧ r=19))
    (no447 : ¬ (p=4 ∧ q=4 ∧ r=7)) (no455 : ¬ (p=4 ∧ q=5 ∧ r=5)) :
    reciprocalSum p q r ≤ 173 / 276 := by
  by_contra! high
  have lower : (103/165 : ℚ) < reciprocalSum p q r := lt_trans (by norm_num) high
  rcases (gap_at_3511 hp hq hr pq qr upper).mp lower with ⟨rfl,rfl,small⟩ | h | h
  · rcases small with rfl | rfl | rfl | rfl
    · exact no13 ⟨rfl,rfl,rfl⟩
    · exact no17 ⟨rfl,rfl,rfl⟩
    · exact no19 ⟨rfl,rfl,rfl⟩
    · norm_num [reciprocalSum] at high
  · exact no447 h
  · exact no455 h

/-- Transfer any positive-denominator reciprocal-sum bound to the original bases. -/
theorem size_bound_of_sum {a b c x y z m n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (eqn : a ^ x + b ^ y = c ^ z)
    (hn : 0 < n) (gap : reciprocalSum x y z ≤ (m : ℚ) / n) :
    (a * b * c) ^ n < (c ^ z) ^ m := by
  have hh : n * (y * z + x * z + x * y) ≤ m * (x * y * z) := by
    unfold reciprocalSum at gap
    have x0 : (0 : ℚ) < x := by exact_mod_cast hx
    have y0 : (0 : ℚ) < y := by exact_mod_cast hy
    have z0 : (0 : ℚ) < z := by exact_mod_cast hz
    have n0 : (0 : ℚ) < n := by exact_mod_cast hn
    field_simp at gap
    exact_mod_cast (show (n : ℚ) * (y * z + x * z + x * y : ℚ) ≤ (m : ℚ) * (x * y * z) by
      nlinarith only [gap])
  let s := c ^ z
  have hs : 0 < s := Nat.pow_pos hc
  have ax : a ^ x < s := by dsimp [s]; have : 0 < b ^ y := Nat.pow_pos hb; omega
  have by' : b ^ y < s := by dsimp [s]; have : 0 < a ^ x := Nat.pow_pos ha; omega
  let d := x * y * z
  have dpos : d ≠ 0 := (Nat.mul_pos (Nat.mul_pos hx hy) hz).ne'
  have ap : a ^ d < s ^ (y * z) := by
    simpa only [← pow_mul, d, Nat.mul_assoc] using Nat.pow_lt_pow_left ax (Nat.mul_pos hy hz).ne'
  have bp : b ^ d < s ^ (x * z) := by
    simpa only [← pow_mul, d, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.pow_lt_pow_left by' (Nat.mul_pos hx hz).ne'
  have cp : c ^ d = s ^ (x * y) := by simp only [s, d, ← pow_mul, Nat.mul_comm z]
  have prodBound : (a * b * c) ^ d < s ^ (y * z + x * z + x * y) := by
    rw [mul_pow, mul_pow, cp, pow_add, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt ap bp) (Nat.pow_pos hs)
  apply (Nat.pow_lt_pow_iff_left dpos).mp
  calc
    ((a * b * c) ^ n) ^ d = ((a * b * c) ^ d) ^ n := Nat.pow_right_comm ..
    _ < (s ^ (y * z + x * z + x * y)) ^ n := Nat.pow_lt_pow_left prodBound hn.ne'
    _ = s ^ (n * (y * z + x * z + x * y)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ s ^ (m * d) := Nat.pow_le_pow_right hs hh
    _ = (s ^ m) ^ d := pow_mul ..

theorem size_bound {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (eqn : a ^ x + b ^ y = c ^ z)
    (gap : reciprocalSum x y z ≤ 71 / 105) : (a * b * c) ^ 105 < (c ^ z) ^ 71 :=
  size_bound_of_sum ha hb hc hx hy hz eqn (by decide) gap

/-- Every choice of reduced divisors giving the gap certifies the height bound
for the original bases and exponents. -/
theorem size_bound_of_divisors {a b c x y z p q r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (eqn : a ^ x + b ^ y = c ^ z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpx : p ∣ x) (hqy : q ∣ y) (hrz : r ∣ z) (gap : reciprocalSum p q r ≤ 71 / 105) :
    (a * b * c) ^ 105 < (c ^ z) ^ 71 :=
  size_bound ha hb hc hx hy hz eqn
    ((reciprocalSum_le_of_divisors hp hq hr hx hy hz hpx hqy hrz).trans gap)

end BealSignatureGap
