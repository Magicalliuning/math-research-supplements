import MixedAngle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Angle comparison for actual complex vectors, including zero rows and
nonunit marks. Follows the situation of Li–Wang U117 equation (11). -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate Real
namespace Qutrit.U117
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def remVec (u v : E) : E := v - ⟪u,v⟫_ℂ • u

theorem rem_inner {u : E} (hu : ‖u‖ = 1) (v w : E) :
    ⟪remVec u v, remVec u w⟫_ℂ =
      ⟪v,w⟫_ℂ - conj ⟪u,v⟫_ℂ * ⟪u,w⟫_ℂ := by
  simp only [remVec, inner_sub_left, inner_sub_right, inner_smul_right,inner_smul_left,
    inner_self_eq_norm_sq_to_K,hu]
  rw [inner_conj_symm,RCLike.ofReal_one]
  ring

theorem rem_sq {u : E} (hu : ‖u‖ = 1) (v : E) :
    ‖remVec u v‖^2 = ‖v‖^2 - ‖⟪u,v⟫_ℂ‖^2 := by
  have he := rem_inner hu v v
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
  exact he

def corr (v w : E) : ℝ :=
  max 0 (‖⟪v,w⟫_ℂ‖ - √((1-‖v‖^2)*(1-‖w‖^2)))

theorem correlation_geo {u v w : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖⟪u,v⟫_ℂ‖^2 * ‖⟪u,w⟫_ℂ‖^2 ≤
      (corr v w + √(1-‖⟪u,v⟫_ℂ‖^2) * √(1-‖⟪u,w⟫_ℂ‖^2))^2 := by
  have hs (y : E) : 1 - ‖⟪u,y⟫_ℂ‖^2 - (1-‖y‖^2) = ‖remVec u y‖^2 := by
    rw [rem_sq hu]; ring
  have hb : ‖⟪u,v⟫_ℂ‖ * ‖⟪u,w⟫_ℂ‖ ≤ ‖⟪v,w⟫_ℂ‖ + ‖remVec u v‖*‖remVec u w‖ := by
    have h := norm_sub_le ⟪v,w⟫_ℂ ⟪remVec u v,remVec u w⟫_ℂ
    refine le_trans ?_ (h.trans (add_le_add_right (norm_inner_le_norm _ _) _))
    rw [rem_inner hu,sub_sub_cancel,norm_mul,RCLike.norm_conj]
  unfold corr
  apply scalar_geometry (sq_nonneg _) (sq_nonneg _)
  · nlinarith [norm_nonneg v]
  · nlinarith [norm_nonneg w]
  · linarith [hs v,sq_nonneg ‖remVec u v‖]
  · linarith [hs w,sq_nonneg ‖remVec u w‖]
  · rw [hs,hs,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    exact hb

theorem complex_angle {u v w : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hd : 0 ≤ D a b r) :
    D a b r * (1 - theta a b * corr v w ^ 2) ≤
      (1-r*a*‖⟪u,v⟫_ℂ‖^2)*(1-r*b*‖⟪u,w⟫_ℂ‖^2) := by
  refine angle_bound ha hb hr hd ?_ ?_ (sq_nonneg _) (correlation_geo hu hv hw)
  · nlinarith [sq_nonneg ‖remVec u v‖,rem_sq hu v,norm_nonneg v]
  · nlinarith [sq_nonneg ‖remVec u w‖,rem_sq hu w,norm_nonneg w]

#print axioms complex_angle
end Qutrit.U117
