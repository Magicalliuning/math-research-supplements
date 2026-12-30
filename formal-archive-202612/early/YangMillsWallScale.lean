import Mathlib

namespace YangMillsWallScale
open Finset
noncomputable section

/-- An eighth-power boundary variance through b only needs to reach
the fourth root of D at fixed physical volume to control this sector. -/
theorem scale_test {L D b volumeFactor K : ℝ} (hL : 0≤L) (hD : 0<D)
    (hb : 0<b) (phys : L≤volumeFactor*D)
    (reach : D^2≤K*b^8) :
    L^3/b^8 ≤ volumeFactor^3*K*D := by
  apply (div_le_iff₀ (by positivity)).mpr
  have hv : 0 ≤ volumeFactor := nonneg_of_mul_nonneg_left (hL.trans phys) hD
  have h := pow_le_pow_left₀ hL phys 3
  have h2 := mul_le_mul_of_nonneg_left reach (mul_nonneg (pow_nonneg hv 3) hD.le)
  nlinarith only [h,h2]

/-- A sequence of annular conditional-expectation contractions by 1/4
in squared norm propagates the already small variance at the first wall. -/
theorem annular_iteration (v : ℕ → ℝ) (step : ∀ j, 4*v (j+1)≤v j) (n : ℕ) :
    4^n * v n ≤ v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (step n) (by positivity : 0≤(4:ℝ)^n)
    rw [pow_succ]
    nlinarith only [ih,h]

/-- Positive heat readout for a vector at b lattice steps; m is held
in physical units. This controls actual mass of the spectral window. -/
theorem low_window {mass heat cap b D m : ℝ} (h : Real.exp (-(b*m/D))*mass ≤ heat)
    (reading : heat ≤ cap/b^8) :
    mass ≤ Real.exp (b*m/D)*(cap/b^8) := by
  have h' := mul_le_mul_of_nonneg_left (h.trans reading) (Real.exp_pos (b*m/D)).le
  rwa [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h'

/-- If all but n exceptional annuli contract at the critical squared
rate, their cumulative price is one factor K^2 for each exception. -/
theorem annular_loss (v loss : ℕ → ℝ) {K : ℝ} (hk : 0<K)
    (start : loss 0=1) (hl : ∀ j, 0<loss j)
    (step : ∀ j, K^2*v (j+1)*loss j ≤ v j*loss (j+1)) (n : ℕ) :
    (K^2)^n*v n ≤ v 0*loss n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have hs := mul_le_mul_of_nonneg_left (step n) (by positivity : 0≤(K^2)^n)
    have hh := mul_le_mul_of_nonneg_right ih (hl (n+1)).le
    apply (le_of_mul_le_mul_right (a := loss n) _ (hl n))
    rw [pow_succ]
    nlinarith only [hs,hh]

/-- When the variance remains comparable to the square of the central
Dirichlet deficit, a fixed large dilation beats the critical rate. -/
theorem controlled_annulus {u v R K c C : ℝ}
    (hR : 0<R) (hK : 0<K) (floorV : c/R^8≤v)
    (ceiling : u≤C/(K*R)^8) (margin : 2*C≤c*K^6) :
    2*K^2*u≤v := by
  have h := mul_le_mul_of_nonneg_left ceiling (show 0≤2*K^2 by positivity)
  apply h.trans (_root_.le_trans ?_ floorV)
  rw [mul_div_assoc', mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb := mul_le_mul_of_nonneg_right margin
    (show 0 ≤ K^2*R^8 by positivity)
  nlinarith only [hb]

end
end YangMillsWallScale
