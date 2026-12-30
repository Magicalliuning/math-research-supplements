import Mathlib

/-! Scalar interpolation and a deterministic recursion on a constant block interval.
No Yang--Mills mass-gap hypothesis or conclusion. -/
noncomputable section
namespace ScaleRamp
open Finset

def rate (x : ℕ → ℝ) (s h : ℕ) := (x (h+1)-x h)/((h:ℝ)-s)

def y (x : ℕ → ℝ) (s h j : ℕ) :=
  if j < s then x j else if j < h then x j + ((j:ℝ)-s) * rate x s h else x (j+1)

variable (x : ℕ → ℝ) {s h n j : ℕ}

theorem early (hs : s < h) (hj : j ≤ s) : y x s h j = x j := by
  rcases hj.eq_or_lt with rfl | hj
  · simp [y,hs]
  · simp [y,hj]

theorem late (hs : s < h) (hj : h ≤ j) : y x s h j = x (j+1) := by
  simp [y,not_lt.mpr hj, not_lt.mpr (hs.le.trans hj)]

theorem ramp (hs : s < h) (hh : s ≤ j) (hj : j ≤ h) :
    y x s h j = x j + ((j:ℝ)-s) * rate x s h := by
  rcases hj.eq_or_lt with rfl | hj
  · rw [late x hs le_rfl, rate, mul_div_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (show (s:ℝ) < j by exact_mod_cast hs)))]
    ring
  · simp [y,not_lt.mpr hh,hj]

theorem increment (hs : s ≤ j) (hj : j < h) :
    y x s h (j+1) - y x s h j = x (j+1) - x j + rate x s h := by
  rw [ramp x (hs.trans_lt hj) (by omega) hj, ramp x (hs.trans_lt hj) hs hj.le,
      Nat.cast_succ]
  ring

theorem budget (l d : ℕ → ℝ) (hs : s < h) (_hn : h ≤ n) {η : ℝ}
    (source : ∀ k, k ≤ n → |x (k+1)-x k-l k| ≤ d k)
    (margin : ∀ k, s ≤ k → k < h → |x (k+1)-x k-l k| ≤ d k-η)
    (space : |rate x s h| ≤ η)
    (flat : ∀ k, h ≤ k → k < n → l (k+1) = l k ∧ d (k+1) = d k)
    (hj : j < n) : |y x s h (j+1) - y x s h j - l j| ≤ d j := by
  by_cases ho : j < s
  · rw [early x hs ho, early x hs ho.le]
    exact source j hj.le
  by_cases hi : j < h
  · rw [increment x (not_lt.mp ho) hi, add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (margin j (not_lt.mp ho) hi) space).trans
      (by linarith))
  have h0 := not_lt.mp hi
  have t := source (j+1) hj
  rw [(flat j h0 hj).1,(flat j h0 hj).2] at t
  rw [late x hs (by omega : h ≤ j+1), late x hs h0]
  exact t

theorem equalSide (D q period : ℕ) (Dnext : ℕ) (e : Dnext = D*q) :
    (period*q)*D = period*Dnext := by rw [e]; ring

/-- Same terminal datum and same backward operations on a suffix give
the very same data there. Applied after identifying equal-side spaces. -/
theorem transport {A : Type} (f g : ℕ → A) (P : ℕ → A → A)
    (last : f n = g (n+1))
    (one : ∀ i, h ≤ i → i < n → f i = P i (f (i+1)))
    (two : ∀ i, h ≤ i → i < n → g (i+1) = P i (g (i+1+1)))
    (hj : h ≤ j) (ht : j ≤ n) : f j = g (j+1) := by
  induction ht using Nat.decreasingInduction with
  | self => exact last
  | of_succ i hi ih =>
    rw [one i hj hi,two i hj hi,ih (by omega)]

theorem localPrice {c b r u : ℝ} (hc : 0 < c) (hb : 0 < b) (hu : 0 < u)
    (h1 : c*b*u ≤ r) {e : ℝ} (h2 : |e| ≤ c*u) :
    |e/r| ≤ 1/b := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  rw [abs_div, abs_of_pos hr, div_le_div_iff₀ hr hb,one_mul]
  exact (mul_le_mul_of_nonneg_right h2 hb.le).trans (by linarith)

theorem tel (j : ℕ) (hj : 1 ≤ j) :
    (1/(j:ℝ))^2 ≤ 2 * (1/(j:ℝ)-1/((j:ℝ)+1)) := by
  have h : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have t : 0 < (j:ℝ) := by linarith
  field_simp
  linarith

theorem cost (s n : ℕ) (hs : 1 ≤ s) :
    (∑ j ∈ Ico s n, (1/(j:ℝ))^2) ≤ 2/(s:ℝ) := by
  by_cases hn : s ≤ n
  · suffices (∑ j ∈ Ico s n, (1/(j:ℝ))^2) ≤ 2/(s:ℝ)-2/(n:ℝ) by
      exact this.trans (sub_le_self _ (by positivity))
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn, Nat.cast_succ]
      have aux := tel n (hs.trans hn)
      simp only [div_eq_mul_inv] at aux ih ⊢
      linarith
  · rw [Ico_eq_empty_of_le (not_le.mp hn).le, sum_empty]
    positivity
end ScaleRamp

#print axioms ScaleRamp.early
#print axioms ScaleRamp.late
#print axioms ScaleRamp.ramp
#print axioms ScaleRamp.increment
#print axioms ScaleRamp.budget
#print axioms ScaleRamp.equalSide
#print axioms ScaleRamp.transport
#print axioms ScaleRamp.localPrice
#print axioms ScaleRamp.tel
#print axioms ScaleRamp.cost
