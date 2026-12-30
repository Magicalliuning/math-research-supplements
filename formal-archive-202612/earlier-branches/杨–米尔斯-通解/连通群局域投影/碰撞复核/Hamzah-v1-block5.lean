import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option linter.unusedVariables true

namespace Paradox16_YangMills_Lock_1155D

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

/-- Mass-gap lock boundary map `muToRho(mu) = 1 - |1 - mu|` for `mu` in `[0, 1]`. -/
noncomputable def muToRho (mu : ℝ) : ℝ :=
  1 - |1 - mu|

/-- 1155D Jacobian determinant of `rho`. -/
noncomputable def jacobianDet1155D (rho : ℝ) : ℝ :=
  ((rho + epsFloor) / (1 + epsFloor)) * gateRatio

/-- Coupled 1155D Yang-Mills mass-gap lock action functional. -/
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

theorem gap_lock_action_nonneg (mu gapErr : ℝ)
    (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1) (hc : 0 ≤ gapErr) :
    0 ≤ gapLockAction1155D mu gapErr := by
  obtain ⟨hr0, hr1⟩ := muToRho_in_unit_interval mu hm0 hm1
  obtain ⟨hJpos, _⟩ := jacobian_det_1155d_bounded (muToRho mu) hr0 hr1
  unfold gapLockAction1155D
  dsimp only
  have hsq : 0 ≤ (1 - muToRho mu) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ jacobianDet1155D (muToRho mu) * gapErr :=
    mul_nonneg (le_of_lt hJpos) hc
  linarith

theorem gap_lock_iff (mu gapErr : ℝ)
    (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1) (hc : 0 ≤ gapErr) :
    gapLockAction1155D mu gapErr = 0 ↔ (gapErr = 0 ∧ mu = 1) := by
  obtain ⟨hr0, hr1⟩ := muToRho_in_unit_interval mu hm0 hm1
  obtain ⟨hJpos, _⟩ := jacobian_det_1155d_bounded (muToRho mu) hr0 hr1
  unfold gapLockAction1155D
  dsimp only
  constructor
  · intro hzero
    have hsq : 0 ≤ (1 - muToRho mu) ^ 2 := sq_nonneg _
    have hprod : 0 ≤ jacobianDet1155D (muToRho mu) * gapErr :=
      mul_nonneg (le_of_lt hJpos) hc
    have hsq_zero : (1 - muToRho mu) ^ 2 = 0 := by linarith
    have hprod_zero : jacobianDet1155D (muToRho mu) * gapErr = 0 := by linarith
    have h1_minus_rho : 1 - muToRho mu = 0 := sq_eq_zero_iff.mp hsq_zero
    have hrho_one : muToRho mu = 1 := by linarith
    have hmu_one : mu = 1 := (muToRho_eq_one_iff mu).mp hrho_one
    have hJ_ne : jacobianDet1155D (muToRho mu) ≠ 0 := ne_of_gt hJpos
    have hc_zero : gapErr = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hJ_ne
    exact ⟨hc_zero, hmu_one⟩
  · rintro ⟨hc_zero, hmu_one⟩
    have hrho_one : muToRho mu = 1 := (muToRho_eq_one_iff mu).mpr hmu_one
    rw [hrho_one, hc_zero]
    ring

#print axioms muToRho_in_unit_interval
#print axioms muToRho_eq_one_iff
#print axioms gap_lock_action_nonneg
#print axioms gap_lock_iff

end Paradox16_YangMills_Lock_1155D
