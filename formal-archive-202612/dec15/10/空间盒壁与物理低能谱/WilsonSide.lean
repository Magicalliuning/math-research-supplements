import Mathlib

namespace WilsonSide
open Finset

/-- A uniform estimate on the rows relative to the terminal mixture,
    even when the distribution of the initial state is tilted. -/
theorem row_mix {ι : Type*} [Fintype ι] (p w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    {d : ℝ} (h : ∀ i j, |p i - p j| ≤ d * p j) (i : ι) :
    |p i - ∑ j, w j * p j| ≤ d * ∑ j, w j * p j := by
  have key : p i - ∑ j, w j * p j = ∑ j, w j * (p i - p j) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  rw [key, mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw j), mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (h i j) (hw j)

/-- The determinant controlling the normalized one-row and one-column
    marginals costs at most 4d, before division by their product. -/
theorem cross_error {a b c z d : ℝ} (hs : d ≤ 1)
    (ha : |a-1| ≤ d) (hb : |b-1| ≤ d) (hc : |c-1| ≤ d)
    (hz : |z-1| ≤ d) : |a*z-b*c| ≤ 4*d := by
  have pair (x y : ℝ) (hx : |x-1| ≤ d) (hy : |y-1| ≤ d) :
      (1-d)^2 ≤ x*y ∧ x*y ≤ (1+d)^2 := by
    obtain ⟨lx,ux⟩ := abs_le.mp hx
    obtain ⟨ly,uy⟩ := abs_le.mp hy
    have h0 := sub_nonneg.mpr hs
    have hx0 : 0 ≤ x := by linarith
    have hy0 : 0 ≤ y := by linarith
    rw [sq, sq]
    exact ⟨mul_le_mul (by linarith) (by linarith) h0 hx0,
      mul_le_mul (by linarith) (by linarith) hy0 (by linarith)⟩
  obtain ⟨l,u⟩ := pair a z ha hz
  obtain ⟨l',u'⟩ := pair b c hb hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Good joint-moment error plus a bad joint-moment bound suffices.
    No bound on the separate endpoint second moments on the bad set. -/
theorem thermal_recovery (A K : E → E) (B : E → E → ℝ) {d e : ℝ}
    (bad : ∀ x y, |B x y| ≤ e*‖x‖*‖y‖)
    (good : ∀ x y, |inner ℝ x (A y) - B x y - inner ℝ x (K y)| ≤ d*‖x‖*‖y‖)
    (y : E) : ‖A y-K y‖ ≤ (d+e)*‖y‖ := by
  have bound (x : E) : inner ℝ x (A y-K y) ≤ (d+e)*‖y‖*‖x‖ := by
    rw [inner_sub_right]
    linarith only [(abs_le.mp (good x y)).2, (abs_le.mp (bad x y)).2]
  have h := bound (A y-K y)
  rw [real_inner_self_eq_norm_sq, sq] at h
  by_cases hp : 0 < ‖A y-K y‖
  · exact le_of_mul_le_mul_right h hp
  · have hz : ‖A y-K y‖ = 0 := le_antisymm (not_lt.mp hp) (norm_nonneg _)
    rw [hz]
    by_cases hy : 0 < ‖y‖
    · have hd := (abs_nonneg _).trans (good y y)
      have he := (abs_nonneg _).trans (bad y y)
      exact le_of_mul_le_mul_right (by linarith) hy
    · rw [le_antisymm (not_lt.mp hy) (norm_nonneg _), mul_zero]

omit [InnerProductSpace ℝ E] in
/-- Reversing the wall prediction gives a uniform lower frame bound
    on the whole low window. -/
theorem low_window (x : E) (j rj : F) {q d : ℝ} (h : ‖rj‖ = ‖j‖)
    (heat : q*‖x‖^2 ≤ inner ℝ j rj + d*‖x‖^2) :
    (q-d)*‖x‖^2 ≤ ‖j‖^2 := by
  have u := real_inner_le_norm j rj
  rw [h] at u
  linarith only [u, heat]

/-- Transfer of a nonzero eigendirection without normality of UV. -/
theorem swap_eigen (U : E →ₗ[ℝ] F) (V : F →ₗ[ℝ] E)
    {x : E} (hx : x ≠ 0) {a : ℝ} (ha : a ≠ 0) (h : V (U x) = a • x) :
    U x ≠ 0 ∧ U (V (U x)) = a • U x := by
  constructor
  · intro hz
    rw [hz, map_zero] at h
    exact (smul_ne_zero ha hx) h.symm
  · rw [h, map_smul]

end WilsonSide
#print axioms WilsonSide.row_mix
#print axioms WilsonSide.cross_error
#print axioms WilsonSide.thermal_recovery
#print axioms WilsonSide.low_window
#print axioms WilsonSide.swap_eigen
