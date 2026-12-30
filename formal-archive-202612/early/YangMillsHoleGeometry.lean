import YangMillsMatrixBalls
import YangMillsBoundaryHarnack

namespace YangMillsHoleGeometry
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMatrixBalls YangMillsWilsonLink YangMillsWilsonSlab YangMillsPlaquette
open YangMillsBoundaryHarnack
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem chord_symm (u v : g.image) : chord u v=chord v u := norm_sub_rev ..

theorem gauge_step (p q u : g.image) :
    chord (p*u*q⁻¹) 1 ≤ chord u 1+chord p q := by
  have h := chord_triangle (p*u*q⁻¹) (p*1*q⁻¹) 1
  rw [chord_right,chord_left,mul_one] at h
  simpa only [show chord (p*q⁻¹) 1=chord p q by
    simpa only [mul_inv_cancel, mul_one] using (chord_right p q q⁻¹)] using h

/-- Transport along one plaquette changes a comparison path by its
holonomy cost. Concatenation does not amplify the defect. -/
theorem move_square (a b c d left right : g.image) :
    chord (left*(a*b)*right) (left*(c*d)*right) = chord (a*b*(c*d)⁻¹) 1 := by
  rw [chord_right,chord_left]
  simpa only [mul_inv_cancel] using (chord_right (a*b) (c*d) (c*d)⁻¹).symm

theorem path_moves (z : ℕ → g.image) {r : ℝ} (step : ∀ i, chord (z i) (z (i+1)) ≤ r)
    (n : ℕ) : chord (z 0) (z n) ≤ (n:ℝ)*r := by
  induction n with
  | zero => simp [chord]
  | succ n ih =>
    calc
      _ ≤ chord (z 0) (z n)+chord (z n) (z (n+1)) := chord_triangle .. 
      _ ≤ n*r+r := add_le_add ih (step n)
      _ = _ := by push_cast; ring

/-- In temporal gauge, if a row lies in a common latent tube every
modified mixed plaquette has bounded action in the actual Wilson kernel. -/
theorem mixed_tube (U V W : Slice g l) (τ : Temporal g l) (e : SpatialEdge l)
    {a b : ℝ} (ha : chord (U e) (W e) ≤ a) (hb : chord (mixed W V τ e) 1 ≤ b) :
    2*((g.n+1:ℕ):ℝ)*penalty (mixed U V τ e) ≤ (a+b)^2 := by
  have h := chord_triangle (mixed U V τ e) (mixed W V τ e) 1
  have iden : chord (mixed U V τ e) (mixed W V τ e)=chord (U e) (W e) :=
    chord_right _ _ _
  rw [iden] at h
  rw [← chord_penalty]
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith [norm_nonneg (U e).val.val,show 0 ≤ chord (U e) (W e) from norm_nonneg _,show 0 ≤ chord (mixed W V τ e) 1 from norm_nonneg _])).mpr
  exact h.trans (add_le_add ha hb)

theorem tube_weight {ι : Type*} (B : Finset ι) (c : ι → ℝ) {β C : ℝ} (hb : 0 ≤ β)
    (h : ∀ i ∈ B, c i ≤ C) :
    Real.exp (-β*(B.card*C)) ≤ ∏ i ∈ B, Real.exp (-β*c i) := by
  rw [← Real.exp_sum,← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have bound := Finset.sum_le_sum h
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  nlinarith [mul_le_mul_of_nonneg_left bound hb]
end
end YangMillsHoleGeometry
