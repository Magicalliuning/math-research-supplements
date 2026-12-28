import Mathlib
/-! Exact half-period identities and a window-mass estimate.
    This file proves auxiliary statements only. -/

namespace DiagonalWilson

open Finset
variable {G : Type*} [AddCommGroup G]

/-- A single tangential coordinate, with modulus twice the half-period.
The first argument of S is a time coordinate and the second is axis 3. -/
theorem antipode (S : G → G → ℝ)
    (rev : ∀ x y, S (-y) (-x) = S x y)
    (N : G) (period : -N = N) (s j : G) :
    S (N - s + j) (N - s - j) = S (s + (j + N)) (s - (j + N)) := by
  rw [← rev (N - s + j) (N - s - j)]
  congr 1
  · calc
      _ = s + (j + -N) := by abel
      _ = _ := by rw [period]
  · abel

/-- A half-period translation of the first factor changes a character sum
by its parity. Applies to real or complex Fourier weights in a ring. -/
theorem parity_sum [Fintype G] {K : Type*} [CommRing K] (g χ : G → K) (h : G)
    (sign : K) (parity : ∀ j, χ (j + h) = sign * χ j) (inv : sign * sign = 1) :
    ∑ j, χ j * g (j + h) = sign * ∑ j, χ j * g j := by
  calc
    _ = ∑ j, sign * (χ (j + h) * g (j + h)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [parity]
      calc
        _ = sign * sign * (χ i * g (i + h)) := by rw [inv, one_mul]
        _ = _ := by ring
    _ = sign * ∑ j, χ j * g j := by
      rw [← Finset.mul_sum]
      exact congrArg (sign * ·) (Equiv.sum_comp (Equiv.addRight h) (fun j => χ j * g j))

/-- A correction restoring positivity costs at least the sum of the
negative diagonal defects on the selected orthonormal modes. -/
theorem correction {I : Type*} (B : Finset I) (g e : I → ℝ)
    (h : ∀ i ∈ B, 0 ≤ -g i + e i) :
    ∑ i ∈ B, g i ≤ ∑ i ∈ B, e i := by
  exact Finset.sum_le_sum fun i hi => by linarith only [h i hi]

/-- Half the retained mass, given a second moment and the tail inequality.
R is the window radius in rescaled momentum. -/
theorem window (A R T M C tail kept : ℝ) (hr : 0 < R)
    (hm : T * M ≤ C * A)
    (hb : R ^ 2 * tail ≤ T * M) (ha : kept = A - tail) :
    A / 2 * (1 - C / R^2) ≤ kept / 2 := by
  have hu : tail ≤ C * A / R^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr)]
    simpa [mul_comm] using hb.trans hm
  rw [ha]
  have hq : A / 2 * (1 - C / R^2) = (A - C * A / R^2) / 2 := by ring
  rw [hq]
  linarith

/-- Discrete Fourier bound for the convex extension used in the proof.
For the real cosine of a nonzero cyclic frequency take gap = 4 sin²(ω/2).
The argument is an exact summation by parts on a finite group. -/
theorem convex_symbol [Fintype G] (b φ : G → ℝ) (t : G) (gap : ℝ)
    (hφ : φ 0 = 1) (range : ∀ i, -1 ≤ φ i ∧ φ i ≤ 1)
    (mode : ∀ i, 2 * φ i - φ (i+t) - φ (i-t) = gap * φ i)
    (cv : ∀ i, i ≠ 0 → 0 ≤ b (i+t) + b (i-t) - 2 * b i) :
    0 ≤ gap * ∑ i, φ i * b i ∧
    gap * ∑ i, φ i * b i ≤ 2 * (2 * b 0 - b (0+t) - b (0-t)) := by
  classical
  let d := fun i => b (i+t) + b (i-t) - 2 * b i
  have shift (a : G) (f : G → ℝ) : ∑ i, f (i+a) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight a) f
  have dz : ∑ i, d i = 0 := by
    simp only [d, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, shift]
    ring
  have ha : ∑ i, φ i * b (i+t) = ∑ i, φ (i-t) * b i := by
    simpa only [add_sub_cancel_right] using shift t (fun i => φ (i-t) * b i)
  have hb : ∑ i, φ i * b (i-t) = ∑ i, φ (i+t) * b i := by
    simpa only [sub_eq_add_neg, neg_add_cancel_right] using
      shift (-t) (fun i => φ (i+t) * b i)
  have eq : gap * ∑ i, φ i * b i = ∑ i, (1 - φ i) * d i := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, dz, zero_sub, Finset.mul_sum]
    simp_rw [← mul_assoc, ← mode]
    have m2 (x y : ℝ) : x * (2 * y) = 2 * x * y := by ring
    simp only [d, mul_sub, mul_add, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ha, hb, m2]
    ring
  rw [eq]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : i = 0
    · simp [hi, hφ]
    exact mul_nonneg (sub_nonneg.mpr (range i).2) (cv i hi)
  · have maj : ∀ i, (1 - φ i) * d i ≤ 2 * d i - (if i = 0 then 2 * d 0 else 0) := by
      intro i
      by_cases hi : i = 0
      · simp [hi, hφ]
      rw [if_neg hi, sub_zero]
      exact mul_le_mul_of_nonneg_right (by linarith [(range i).1]) (cv i hi)
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => maj i)).trans
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, dz]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, d]
    linarith

end DiagonalWilson
#print axioms DiagonalWilson.antipode
#print axioms DiagonalWilson.parity_sum
#print axioms DiagonalWilson.correction
#print axioms DiagonalWilson.window
#print axioms DiagonalWilson.convex_symbol
