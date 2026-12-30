import SectionAngle

/-! The quantitative gain over three fifths. The variable z is the inradius
divided by sqrt(3), and G is the normalized fourth radial moment. -/
noncomputable section
open Set MeasureTheory Real
namespace FourSection

def clipped (u x : ℝ) := max 1 ((1-2*u) / max (24/25) (cos x))

lemma clipped_bound (u : ℝ) :
    theta*(1+3/4*(2/75-2*u)) ≤ ∫ x in (0:ℝ)..theta, clipped u x ^ 4 := by
  have hc : Continuous (clipped u) := by
    unfold clipped
    exact continuous_const.max (continuous_const.div (continuous_const.max Real.continuous_cos)
      (fun x => (lt_of_lt_of_le (by norm_num : (0:ℝ)<24/25) (le_max_left _ _)).ne'))
  apply radial_integral hc (fun _ _ => le_max_left _ _)
  intro x hx
  have hl := (cos_small hx.1 hx.2).1
  rw [clipped,max_eq_right hl]
  exact (div_le_iff₀ (show 0 < cos x by linarith)).mp (le_max_right _ _)

theorem gain {z u G m : ℝ} (hz : 1 ≤ z) (he : z^2=1+u)
    (hG : 1 ≤ G) (hM : 3*π/16*z^3*G ≤ m)
    (h : u ≤ 1/75 → (∫ x in (0:ℝ)..theta, clipped u x ^ 4) ≤ theta*G) :
    1201/2000 < m := by
  have hu : 0 ≤ u := by nlinarith
  have hb : 1+3*u/2 ≤ z^3 := by
    linarith only [he,mul_nonneg (sq_nonneg (z-1)) (show 0 ≤ 2*z+1 by linarith)]
  have hj : 51/50 ≤ z^3*G := by
    have hsplit := mul_nonneg (show 0 ≤ z^3-1 by linarith) (sub_nonneg.mpr hG)
    rcases le_total u (1/75) with h'|h'
    · have hv := (clipped_bound u).trans (h h')
      have hv' := le_of_mul_le_mul_left hv (show 0 < theta by unfold theta; positivity)
      linarith
    linarith
  have hπ : (3:ℝ)*(157/50)/16 < 3*π/16 := by linarith [Real.pi_gt_d2]
  have h' := mul_lt_mul_of_pos_right hπ (show 0 < z^3*G by linarith)
  linarith only [hj,h',hM]

theorem buffer {m : ℝ} (hm : 1201/2000 ≤ m) :
    0 < m ∧ 3/(5*m) ≤ 1200/1201 := by
  have hp : 0 < m := by linarith
  exact ⟨hp,(div_le_iff₀ (by positivity : 0 < 5*m)).mpr (by linarith)⟩

#print axioms gain
#print axioms buffer
end FourSection
