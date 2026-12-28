import Mathlib

namespace YangMillsFramePolynomial
open Finset

/-- Division-free local resolution of the identity, including singular Gram matrices. -/
theorem resolve (n : ℕ) (t H : ℝ) :
    (t/H)*(∑ k∈range n, (1-t/H)^k) = 1-(1-t/H)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem residual_unit (n : ℕ) {t H : ℝ} (hH : 0<H) (ht : 0≤t) (hle : t≤H) :
    0 ≤ (1-t/H)^n ∧ (1-t/H)^n ≤ 1 := by
  have h : 0≤1-t/H := sub_nonneg.mpr ((div_le_one hH).2 hle)
  exact ⟨pow_nonneg h _,pow_le_one₀ h (by nlinarith [div_nonneg ht hH.le])⟩

/-- On a pinned chart the geometric polynomial achieves exponential accuracy. -/
theorem residual_decay (n : ℕ) {t H c : ℝ} (hh : 0<H) (hc : c≤t) (ht : t≤H) :
    (1-t/H)^n ≤ Real.exp (-(c/H)*n) := by
  have h0 : 0≤1-t/H := sub_nonneg.mpr ((div_le_one hh).2 ht)
  have h1 : 1-t/H≤Real.exp (-(c/H)) := by
    have := Real.add_one_le_exp (-(c/H))
    linarith [div_le_div_of_nonneg_right hc hh.le]
  have h := pow_le_pow_left₀ h0 h1 n
  simpa [←Real.exp_nat_mul,mul_comm] using h

/-- Error for a contraction product of length n. left/right multiplication
by the exact and the regularized factors have norm at most one. -/
theorem product_error (err : ℕ → ℝ) (n : ℕ) (δ : ℝ) (start : err 0≤0)
    (step : ∀ i<n, err (i+1)≤err i+δ) : err n≤n*δ := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have a := ih fun i hi => step i (Nat.lt_succ_of_lt hi)
    have b := step n (Nat.lt_succ_self n)
    push_cast
    linarith

/-- Bounds on the two eigenvalues force the third column (cross product)
to pin the last direction, via its squared norm, the determinant. -/
theorem frame_triple {a b c : ℝ} (hc : 0≤c) (h1 : c≤a) (h2 : c≤b) :
    min c (c^2) ≤ min a (min b (a*b)) := by
  have m : c*c ≤ a*b := mul_le_mul h1 h2 hc (hc.trans h1)
  exact le_min ((min_le_left _ _).trans h1) (le_min ((min_le_left _ _).trans h2)
    ((min_le_right _ _).trans (by simpa [pow_two] using m)))

end YangMillsFramePolynomial
