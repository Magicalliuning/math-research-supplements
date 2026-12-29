import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Digit-rigidity and parity-lock bounds for OEIS A402459 R3.H2

Liuning Peng (@Magicalliuning), 29 December 2026.

Pure Mathlib (Lean 4.33.1) structural obstructions on witnesses `(n, u, x)` of
`OMA.R_oeis_a402459_R3.H2`, where `2 * u - 1` has all ternary digits in `{0, 1}`
and `3^n - 1 - u^2` has all ternary digits in `{0, 1}` (equivalently, every
ternary digit of `u^2` below position `n` lies in `{1, 2}`).
-/

namespace R3H2Gap

/-- Number of nonzero ternary digits below position `n`. -/
def wt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 3 = 0 then 0 else 1) + wt n (x / 3)

/-- Number of ternary digits equal to `1` below position `n`. -/
def wt1 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 3 = 1 then 1 else 0) + wt1 n (x / 3)

/-- Number of ternary digits equal to `2` below position `n`. -/
def wt2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 3 = 2 then 1 else 0) + wt2 n (x / 3)

@[simp] theorem wt_zero (n : ℕ) : wt n 0 = 0 := by
  induction n <;> simp_all [wt]

@[simp] theorem wt1_zero (n : ℕ) : wt1 n 0 = 0 := by
  induction n <;> simp_all [wt1]

@[simp] theorem wt2_zero (n : ℕ) : wt2 n 0 = 0 := by
  induction n <;> simp_all [wt2]

theorem wt_eq_add (n x : ℕ) : wt n x = wt1 n x + wt2 n x := by
  induction n generalizing x with
  | zero => simp [wt, wt1, wt2]
  | succ n ih =>
    rw [wt, wt1, wt2, ih]
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [h] <;> omega

theorem wt_add (n a b : ℕ) : wt n (a + b) ≤ wt n a + wt n b := by
  have aux (m z : ℕ) : wt m (z + 1) ≤ wt m z + 1 := by
    induction m generalizing z with
    | zero => simp [wt]
    | succ m ih =>
      rw [wt, wt]
      by_cases h : z % 3 = 2
      · rw [show (z + 1) / 3 = z / 3 + 1 by omega, if_neg (show z % 3 ≠ 0 by omega)]
        have := ih (z / 3)
        split <;> omega
      rw [show (z + 1) / 3 = z / 3 by omega]
      split <;> split <;> omega
  induction n generalizing a b with
  | zero => simp [wt]
  | succ n ih =>
    rw [wt, wt, wt]
    have hh := ih (a / 3) (b / 3)
    rcases lt_or_ge (a % 3 + b % 3) 3 with h | h
    · rw [show (a + b) / 3 = a / 3 + b / 3 by omega]
      split <;> split <;> split <;> omega
    rw [show (a + b) / 3 = a / 3 + b / 3 + 1 by omega, if_neg (show a % 3 ≠ 0 by omega),
      if_neg (show b % 3 ≠ 0 by omega)]
    have := aux n (a / 3 + b / 3)
    split <;> omega

theorem wt_split (k n x : ℕ) : wt (k + n) x = wt k x + wt n (x / 3 ^ k) := by
  induction k generalizing x with
  | zero => simp [wt]
  | succ k ih =>
    rw [Nat.succ_add, wt, wt, ih, Nat.div_div_eq_div_mul, ← pow_succ', add_assoc]

theorem wt_mono {k n : ℕ} (h : k ≤ n) (x : ℕ) : wt k x ≤ wt n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wt_split]
  omega

theorem wt_le (n x : ℕ) : wt n x ≤ n := by
  induction n generalizing x with
  | zero => simp [wt]
  | succ n ih =>
    rw [wt]; specialize ih (x / 3); split <;> omega

theorem wt_cap {x k : ℕ} (hx : x < 3 ^ k) (n : ℕ) : wt n x ≤ k := by
  have ht := wt_mono (Nat.le_add_left n k) x
  rw [wt_split, Nat.div_eq_of_lt hx, wt_zero] at ht
  have := wt_le k x
  omega

theorem wt_shift (k n x : ℕ) : wt (k + n) (3 ^ k * x) = wt n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, pow_succ', mul_assoc, wt, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    simp [ih]

theorem wt_move (k n x : ℕ) : wt n (3 ^ k * x) ≤ wt n x :=
  (wt_mono (Nat.le_add_left n k) _).trans_eq (wt_shift k n x)

theorem wt_mod_eq (q x : ℕ) : wt q (x % 3 ^ q) = wt q x := by
  induction q generalizing x with
  | zero => simp [wt]
  | succ q ih =>
    have hmod : x % 3 ^ (q + 1) % 3 = x % 3 := by
      rw [pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right 3 _)]
    have hdiv : x % 3 ^ (q + 1) / 3 = x / 3 % 3 ^ q := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [wt, wt, hmod, hdiv, ih]

theorem wt_eq_zero_iff (q x : ℕ) : wt q x = 0 ↔ x % 3 ^ q = 0 := by
  induction q generalizing x with
  | zero => simp [wt, Nat.mod_one]
  | succ q ih =>
    rw [wt, pow_succ']
    constructor
    · intro h
      have h0 : x % 3 = 0 := by split at h <;> omega
      have h1 : wt q (x / 3) = 0 := by omega
      have h2 := (ih (x / 3)).mp h1
      have hdiv : x = 3 * (x / 3) := by omega
      rw [hdiv, Nat.mul_mod_mul_left, h2, mul_zero]
    · intro h
      have h0 : x % 3 = 0 := by
        rw [← Nat.mod_mod_of_dvd x (dvd_mul_right 3 (3 ^ q)), h, Nat.zero_mod]
      have h1 : x / 3 % 3 ^ q = 0 := by
        rw [← Nat.mod_mul_right_div_self, h, Nat.zero_div]
      simp [h0, (ih (x / 3)).mpr h1]

theorem wt_pos_of_mod_ne {q x : ℕ} (h : x % 3 ^ q ≠ 0) : 0 < wt q x := by
  by_contra hc
  exact h ((wt_eq_zero_iff q x).mp (by omega))

theorem wt_two_binary (n k z : ℕ) (hz : z < 3 ^ k) (h2 : ∀ i, z / 3 ^ i % 3 ≤ 1) :
    wt n (2 * z) ≤ wt k z := by
  induction k generalizing z with
  | zero =>
    have : z = 0 := by simpa using hz
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hz
    have h2' : ∀ i, (z / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h2 (i + 1)
    have hm := ih (z / 3) (by omega) h2'
    have he : 2 * z = 2 * (z % 3) + 3 * (2 * (z / 3)) := by
      symm; linear_combination 2 * (Nat.mod_add_div z 3)
    have hd : z % 3 ≤ 1 := by simpa using h2 0
    rw [he, wt]
    have ht := wt_add n (2 * (z % 3)) (3 * (2 * (z / 3)))
    have hs : wt n (3 * (2 * (z / 3))) ≤ wt n (2 * (z / 3)) := by
      simpa [pow_one] using wt_move 1 n (2 * (z / 3))
    interval_cases h : z % 3
    · have : wt n 0 = 0 := wt_zero n
      simp only [mul_zero, ↓reduceIte, zero_add] at ht ⊢; omega
    · have hc := wt_cap (k := 1) (x := 2) (by decide) n
      simp only [mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at ht ⊢; omega

theorem wt_cross_binary (n k l x y : ℕ) (hx : x < 3 ^ k) (hy : y < 3 ^ l)
    (hx2 : ∀ i, x / 3 ^ i % 3 ≤ 1) (hy2 : ∀ i, y / 3 ^ i % 3 ≤ 1) :
    wt n (2 * x * y) ≤ wt k x * wt l y := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hx' : ∀ i, (x / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hx2 (i + 1)
    have hm := ih (x / 3) (by omega) hx'
    have he : 2 * x * y = 2 * (x % 3) * y + 3 * (2 * (x / 3) * y) := by
      symm; linear_combination 2 * y * (Nat.mod_add_div x 3)
    have hd : x % 3 ≤ 1 := by simpa using hx2 0
    rw [he, wt]
    have ht := wt_add n (2 * (x % 3) * y) (3 * (2 * (x / 3) * y))
    have hs : wt n (3 * (2 * (x / 3) * y)) ≤ wt n (2 * (x / 3) * y) := by
      simpa [pow_one] using wt_move 1 n (2 * (x / 3) * y)
    interval_cases h : x % 3
    · simp only [mul_zero, zero_mul, wt_zero, zero_add, ↓reduceIte] at ht ⊢; omega
    · have h2y := wt_two_binary n l y hy hy2
      simp only [mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at ht ⊢
      nlinarith only [ht, hs, hm, h2y]

theorem wt_sq_binary (n k x : ℕ) (hx : x < 3 ^ k) (h2 : ∀ i, x / 3 ^ i % 3 ≤ 1) :
    2 * wt n (x ^ 2) ≤ wt k x * (wt k x + 1) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    rw [pow_succ] at hx
    have hz : x / 3 < 3 ^ k := by omega
    have h2' : ∀ i, (x / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h2 (i + 1)
    have hm := ih (x / 3) hz h2'
    have hd : x % 3 ≤ 1 := by simpa using h2 0
    let d := x % 3
    let z := x / 3
    have he : x ^ 2 = d ^ 2 + (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2) := by
      calc x ^ 2 = (d + 3 * z) ^ 2 := by rw [show d + 3 * z = x from Nat.mod_add_div x 3]
        _ = _ := by ring
    have h1 := wt_add n (d ^ 2) (3 ^ 1 * (2 * d * z) + 3 ^ 2 * z ^ 2)
    have h2a := wt_add n (3 ^ 1 * (2 * d * z)) (3 ^ 2 * z ^ 2)
    have h3 := wt_move 1 n (2 * d * z)
    have h4 := wt_move 2 n (z ^ 2)
    have hstep : wt n (x ^ 2) ≤ wt n (d ^ 2) + wt n (2 * d * z) + wt n (z ^ 2) := by
      rw [he]; omega
    rw [wt]
    change 2 * wt n (x ^ 2) ≤ ((if d = 0 then 0 else 1) + wt k z) *
      ((if d = 0 then 0 else 1) + wt k z + 1)
    have hd_cases : d = 0 ∨ d = 1 := by change x % 3 = 0 ∨ x % 3 = 1; omega
    rcases hd_cases with h | h
    · rw [h] at hstep ⊢
      simp only [↓reduceIte, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, wt_zero]
        at hstep ⊢
      change 2 * wt n (z ^ 2) ≤ wt k z * (wt k z + 1) at hm
      omega
    · rw [h] at hstep ⊢
      have hv := wt_cap (k := 1) (x := 1) (by decide) n
      have hu := wt_two_binary n k z hz h2'
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, one_pow, mul_one] at hstep ⊢
      nlinarith only [hstep, hv, hu, hm]

/-- `a < 3^k` with all ternary digits in `{0, 1}` satisfies `2 * a < 3^k`. -/
theorem binary_bound {k a : ℕ} (ha : a < 3 ^ k) (h : ∀ i, a / 3 ^ i % 3 ≤ 1) :
    2 * a < 3 ^ k := by
  induction k generalizing a with
  | zero => simp at ha; simp [ha]
  | succ k ih =>
    rw [pow_succ'] at ha ⊢
    have h0 : a % 3 ≤ 1 := by simpa using h 0
    have h' : ∀ i, (a / 3) / 3 ^ i % 3 ≤ 1 := by
      intro i; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h (i + 1)
    have hr := ih (by omega : a / 3 < 3 ^ k) h'
    omega

/-- Complementing digits below `3^n`: `3^n - 1 - m` has digits in `{0, 1}` iff every
digit of `m` below position `n` is at least `1`. -/
theorem comp_digits_iff {n m : ℕ} (hm : m < 3 ^ n) :
    (∀ i < n, (3 ^ n - 1 - m) / 3 ^ i % 3 ≤ 1) ↔ (∀ i < n, 1 ≤ m / 3 ^ i % 3) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hdiv_m : m / 3 < 3 ^ n := by rw [pow_succ'] at hm; omega
    have hcomp_eq : 3 ^ (n + 1) - 1 - m = (2 - m % 3) + 3 * (3 ^ n - 1 - m / 3) := by
      have hp : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      have hdm : m % 3 ≤ 2 := by omega
      have : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have hmd := Nat.mod_add_div m 3
      omega
    have h0 : (3 ^ (n + 1) - 1 - m) % 3 = 2 - m % 3 := by
      rw [hcomp_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 - m % 3 < 3)]
    have hdiv : (3 ^ (n + 1) - 1 - m) / 3 = 3 ^ n - 1 - m / 3 := by
      rw [hcomp_eq, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
        Nat.div_eq_of_lt (by omega : 2 - m % 3 < 3), zero_add]
    have hih := ih hdiv_m
    constructor
    · intro h i hi
      cases i with
      | zero =>
        have := h 0 (by omega); simp only [pow_zero, Nat.div_one] at this ⊢; omega
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        apply hih.mp _ i (by omega)
        intro j hj
        rw [← hdiv, Nat.div_div_eq_div_mul, ← pow_succ']
        exact h (j + 1) (by omega)
    · intro h i hi
      cases i with
      | zero =>
        have := h 0 (by omega); simp only [pow_zero, Nat.div_one] at this ⊢; omega
      | succ i =>
        rw [pow_succ' 3 i, ← Nat.div_div_eq_div_mul, hdiv]
        apply hih.mpr _ i (by omega)
        intro j hj
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact h (j + 1) (by omega)

/-- Lower bound on any number whose `r` lowest base-3 digits lie in `{1, 2}`. -/
theorem lower_of_no_zero {r m : ℕ} (h : ∀ i < r, 1 ≤ m / 3 ^ i % 3) :
    3 ^ r - 1 ≤ 2 * m := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have h0 : 1 ≤ m % 3 := by simpa using h 0 (by omega)
    have h' : ∀ i < r, 1 ≤ (m / 3) / 3 ^ i % 3 := by
      intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h (i + 1) (by omega)
    have hr := ih h'
    have hp : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    rw [pow_succ']
    omega

/-- Helper: `3^k % 2 = 1`. -/
theorem pow3_mod2 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Counting `2`s in `u^2` equals the weight of `u^2 - (3^n - 1) / 2`. -/
theorem wt2_eq_wt_shift {n m : ℕ} (hm : m < 3 ^ n) (h : ∀ i < n, 1 ≤ m / 3 ^ i % 3) :
    wt2 n m = wt n (m - (3 ^ n - 1) / 2) := by
  induction n generalizing m with
  | zero => simp [wt, wt2]
  | succ n ih =>
    have hp : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have hodd : 3 ^ n % 2 = 1 := pow3_mod2 n
    have hrep : (3 ^ (n + 1) - 1) / 2 = 1 + 3 * ((3 ^ n - 1) / 2) := by
      rw [pow_succ']; omega
    have hdiv_m : m / 3 < 3 ^ n := by rw [pow_succ'] at hm; omega
    have h0 : 1 ≤ m % 3 := by simpa using h 0 (by omega)
    have h' : ∀ i < n, 1 ≤ (m / 3) / 3 ^ i % 3 := by
      intro i hi; rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h (i + 1) (by omega)
    have hlo : (3 ^ n - 1) / 2 ≤ m / 3 := by have := lower_of_no_zero h'; omega
    have hsub : m - (3 ^ (n + 1) - 1) / 2 = (m % 3 - 1) + 3 * (m / 3 - (3 ^ n - 1) / 2) := by
      rw [hrep]; have := Nat.mod_add_div m 3; omega
    rw [wt2, wt, hsub,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : m % 3 - 1 < 3),
      Nat.add_mul_div_left _ _ (by decide : 0 < 3),
      Nat.div_eq_of_lt (by omega : m % 3 - 1 < 3), zero_add, ih hdiv_m h']
    have hd : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hd with hd | hd <;> simp [hd]

/-- Helper: `3^k % 4 = 1` or `3`. -/
theorem pow3_mod4 (k : ℕ) : 3 ^ k % 4 = 1 ∨ 3 ^ k % 4 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Helper: `3^k % 16 ∈ {1, 3, 9, 11}`. -/
theorem pow3_mod16 (k : ℕ) :
    3 ^ k % 16 = 1 ∨ 3 ^ k % 16 = 3 ∨ 3 ^ k % 16 = 9 ∨ 3 ^ k % 16 = 11 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> decide

end R3H2Gap
