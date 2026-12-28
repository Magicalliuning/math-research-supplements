import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option linter.unusedVariables true

namespace Paradox16_YangMills_Closure_1155D

def dManifoldQ : ℚ := 1155
def dLayerQ : ℚ := 165
def gatesQ : ℚ := 7
def epsFloorQ : ℚ := dManifoldQ / (10 ^ 23)
def gateRatioQ : ℚ := (dLayerQ - gatesQ) / (dLayerQ + gatesQ)

noncomputable def dManifold : ℝ := (dManifoldQ : ℝ)
noncomputable def dLayer : ℝ := (dLayerQ : ℝ)
noncomputable def gates : ℝ := (gatesQ : ℝ)
noncomputable def epsFloor : ℝ := (epsFloorQ : ℝ)
noncomputable def gateRatio : ℝ := (gateRatioQ : ℝ)

lemma one_add_eps_pos : 0 < 1 + epsFloor := by
  unfold epsFloor epsFloorQ dManifoldQ
  norm_num

lemma constants_pos :
    0 < dManifold ∧ 0 < dLayer ∧ 0 < gates ∧
    0 < epsFloor ∧ 0 < gateRatio := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold dManifold dManifoldQ; norm_num
  · unfold dLayer dLayerQ; norm_num
  · unfold gates gatesQ; norm_num
  · unfold epsFloor epsFloorQ dManifoldQ; norm_num
  · unfold gateRatio gateRatioQ dLayerQ gatesQ; norm_num

noncomputable def muToRho (mu : ℝ) : ℝ :=
  1 - |1 - mu|

noncomputable def jacobianDet1155D (rho : ℝ) : ℝ :=
  ((rho + epsFloor) / (1 + epsFloor)) * gateRatio

noncomputable def gapLockAction1155D (mu gapErr : ℝ) : ℝ :=
  let rho := muToRho mu
  (1 - rho) ^ 2 + jacobianDet1155D rho * gapErr

theorem muToRho_in_unit_interval (mu : ℝ) (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1) :
    0 ≤ muToRho mu ∧ muToRho mu ≤ 1 := by
  unfold muToRho
  have habs_nonneg : 0 ≤ |1 - mu| := abs_nonneg _
  have habs_le : |1 - mu| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  constructor <;> linarith

theorem muToRho_eq_one_iff (mu : ℝ) :
    muToRho mu = 1 ↔ mu = 1 := by
  unfold muToRho
  constructor
  · intro h
    have habs_zero : |1 - mu| = 0 := by linarith
    have hsub_zero : 1 - mu = 0 := abs_eq_zero.mp habs_zero
    linarith
  · intro h
    rw [h]
    norm_num

theorem jacobian_det_1155d_bounded (rho : ℝ) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) :
    0 < jacobianDet1155D rho ∧ jacobianDet1155D rho < 1 := by
  obtain ⟨_, _, _, _, hgate⟩ := constants_pos
  have h1eps : 0 < 1 + epsFloor := one_add_eps_pos
  have hnum_pos : 0 < rho + epsFloor := by linarith
  have hfrac_pos : 0 < (rho + epsFloor) / (1 + epsFloor) := div_pos hnum_pos h1eps
  have hfrac_le : (rho + epsFloor) / (1 + epsFloor) ≤ 1 := by
    rw [div_le_one h1eps]
    linarith
  have hgate_lt_one : gateRatio < 1 := by
    unfold gateRatio gateRatioQ dLayerQ gatesQ
    norm_num
  unfold jacobianDet1155D
  constructor
  · exact mul_pos hfrac_pos hgate
  · calc ((rho + epsFloor) / (1 + epsFloor)) * gateRatio
        ≤ 1 * gateRatio := mul_le_mul_of_nonneg_right hfrac_le (le_of_lt hgate)
      _ = gateRatio := one_mul _
      _ < 1 := hgate_lt_one

/-- Boundary lock (`mu = 1` and `gapErr = 0`) forces `S_gap = 0`. -/
theorem boundary_lock_implies_action_zero (mu gapErr : ℝ)
    (h_bound : mu = 1) (h_err_zero : gapErr = 0) :
    gapLockAction1155D mu gapErr = 0 := by
  unfold gapLockAction1155D
  dsimp only
  have hrho_one : muToRho mu = 1 := (muToRho_eq_one_iff mu).mpr h_bound
  rw [hrho_one, h_err_zero]
  ring

/-- Off boundary (`mu ≠ 1`) in `[0, 1]`, even if `gapErr ≥ 0` (including `0`),
`S_gap` remains strictly bounded below by `(1 - rho)^2 > 0`. -/
theorem off_boundary_action_strictly_pos (mu gapErr : ℝ)
    (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1) (h_off : mu ≠ 1) (hc : 0 ≤ gapErr) :
    0 < (1 - muToRho mu) ^ 2 ∧ (1 - muToRho mu) ^ 2 ≤ gapLockAction1155D mu gapErr := by
  obtain ⟨hr0, hr1⟩ := muToRho_in_unit_interval mu hm0 hm1
  obtain ⟨hJpos, _⟩ := jacobian_det_1155d_bounded (muToRho mu) hr0 hr1
  have hrho_ne_one : muToRho mu ≠ 1 := by
    intro h_eq_one
    exact h_off ((muToRho_eq_one_iff mu).mp h_eq_one)
  have h_one_minus_rho_ne : 1 - muToRho mu ≠ 0 := sub_ne_zero.mpr (Ne.symm hrho_ne_one)
  have h_sq_pos : 0 < (1 - muToRho mu) ^ 2 := sq_pos_of_ne_zero h_one_minus_rho_ne
  have h_prod_nonneg : 0 ≤ jacobianDet1155D (muToRho mu) * gapErr :=
    mul_nonneg (le_of_lt hJpos) hc
  unfold gapLockAction1155D
  dsimp only
  exact ⟨h_sq_pos, by linarith⟩

#print axioms boundary_lock_implies_action_zero
#print axioms off_boundary_action_strictly_pos

end Paradox16_YangMills_Closure_1155D
