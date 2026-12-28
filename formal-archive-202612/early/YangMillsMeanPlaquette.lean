import Mathlib

namespace YangMillsMeanPlaquette
open MeasureTheory
noncomputable section

/-- Two temperatures on the very same periodic measure. Jensen costs
one half of beta times the six plaquettes per vertex.  The signs of the
two boundary terms matter for the residual 4/L term. -/
theorem pressure_difference {lo hi e β volume wall a b : ℝ}
    (jensen : 3*β*volume*e ≤ hi-lo)
    (hot : hi ≤ (3*volume-3*wall)*(a+b))
    (cold : -48*volume+(3*volume+wall)*b ≤ lo)
    (ha : 0 ≤ a) (hw : 0 ≤ wall) :
    3*β*volume*e ≤ 48*volume+3*volume*a-4*wall*b := by
  nlinarith [mul_nonneg ha hw]

theorem per_face {L e β volume wall a b : ℝ} (hv : 0 < volume)
    (hl : 0 < L) (boundary : L*wall=volume)
    (bound : 3*β*volume*e ≤ 48*volume+3*volume*a-4*wall*b) :
    β*e ≤ 16+a-4*b/(3*L) := by
  have h := mul_le_mul_of_nonneg_right bound hl.le
  field_simp [ne_of_gt hl]
  apply le_of_mul_le_mul_right (a:=volume)
    (by nlinarith [h,congrArg (fun x : ℝ => 4*x*b) boundary]) hv

/-- With only one slice active, the two temporal neighbors contribute
one quarter each to its curvature. -/
theorem isolated {v curv K B G n : ℝ} (b : 0 < B)
    (stationary : B^2*v+curv ≤ 0) (geom : -(5/2)*B*K ≤ curv)
    (mag : B*K ≤ 2*G*n) : v ≤ 5*G*n/B^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos b)).mpr
  nlinarith

end
end YangMillsMeanPlaquette
