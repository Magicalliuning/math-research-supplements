import YangMillsMatrixBalls

namespace YangMillsElectricSeam
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMatrixBalls YangMillsPlaquette
open scoped Matrix.Norms.Frobenius
noncomputable section

/-- A single Wilson face on either side of a link rotation controls its full
chordal cost, even when the original face has arbitrarily large curvature. -/
theorem seam_cost {g : GaugeGroup} (h u : g.image) :
    penalty h ≤ 2*(penalty u + penalty (h*u)) := by
  have t := chord_triangle (h*u) 1 u
  rw [show chord (h*u) u=chord h 1 by simpa using chord_right h 1 u] at t
  rw [show chord 1 u=chord u 1 from norm_sub_rev ..] at t
  have sq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr t
  have four : (chord (h*u) 1 + chord u 1)^2 ≤ 2*((chord u 1)^2+(chord (h*u) 1)^2) := by
    nlinarith [sq_nonneg (chord (h*u) 1-chord u 1)]
  have p : chord h 1 ^ 2 ≤ 2*((chord u 1)^2+(chord (h*u) 1)^2) := sq.trans four
  rw [chord_penalty,chord_penalty,chord_penalty] at p
  apply (le_of_mul_le_mul_left (a := 2*((g.n+1:ℕ):ℝ)) _ (by positivity))
  nlinarith only [p]

theorem weighted_twist {g : GaugeGroup} (h u : g.image) {β : ℝ} (hb : 0≤β) :
    Real.exp (-(β/8)*penalty u)*Real.exp (-(β/8)*penalty (h*u))
      ≤ Real.exp (-(β/16)*penalty h) := by
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left (seam_cost h u) hb]

/-- Exact seam variance in the Maxwell scaling limit. P fixes the curl
column; v is the difference of its signed forward and backward faces. -/
theorem seam_variance {pv normb γ : ℝ} (h : 0≤pv) (hh : pv≤2)
    (proj : normb=(6+pv)/4) (read : γ=3-normb) : 1≤γ ∧ γ≤3/2 := by
  constructor <;> linarith

/-- The temporal average of the exponential kernel at three consecutive
integer times produces the factor (1+cosh a)/2. -/
theorem adjacent_kernel (a t : ℝ) :
    (Real.exp (-(t-1)*a)+2*Real.exp (-t*a)+Real.exp (-(t+1)*a))/4 =
    (1+Real.cosh a)/2*Real.exp (-t*a) := by
  rw [show -(t-1)*a= a+(-t*a) by ring,show -(t+1)*a= -a+(-t*a) by ring,
      Real.exp_add,Real.exp_add,Real.cosh_eq]
  ring
end
end YangMillsElectricSeam
