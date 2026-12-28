import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option linter.unusedVariables true

namespace Paradox16_YangMillsMassGap_1155D

def dManifoldQ : ℚ := 1155
def dLayerQ : ℚ := 165
def gatesQ : ℚ := 7
def omegaThresholdGHzQ : ℚ := 588 / 50 -- 11.76 GHz
def epsFloorQ : ℚ := dManifoldQ / (10 ^ 23)
def gateRatioQ : ℚ := (dLayerQ - gatesQ) / (dLayerQ + gatesQ)
def glueballMassGeVQ : ℚ := 1720 / 1000 -- 1.720 GeV reference

noncomputable def dManifold : ℝ := (dManifoldQ : ℝ)
noncomputable def dLayer : ℝ := (dLayerQ : ℝ)
noncomputable def gates : ℝ := (gatesQ : ℝ)
noncomputable def omegaThresholdGHz : ℝ := (omegaThresholdGHzQ : ℝ)
noncomputable def epsFloor : ℝ := (epsFloorQ : ℝ)
noncomputable def gateRatio : ℝ := (gateRatioQ : ℝ)
noncomputable def glueballMassGeV : ℝ := (glueballMassGeVQ : ℝ)

lemma one_add_eps_pos : 0 < 1 + epsFloor := by
  unfold epsFloor epsFloorQ dManifoldQ
  norm_num

lemma one_add_rho_pos {rho : ℝ} (hrho0 : 0 ≤ rho) : 0 < 1 + rho := by
  linarith

lemma constants_pos :
    0 < dManifold ∧ 0 < dLayer ∧ 0 < gates ∧
    0 < omegaThresholdGHz ∧ 0 < epsFloor ∧ 0 < gateRatio ∧ 0 < glueballMassGeV := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dManifold dManifoldQ; norm_num
  · unfold dLayer dLayerQ; norm_num
  · unfold gates gatesQ; norm_num
  · unfold omegaThresholdGHz omegaThresholdGHzQ; norm_num
  · unfold epsFloor epsFloorQ dManifoldQ; norm_num
  · unfold gateRatio gateRatioQ dLayerQ gatesQ; norm_num
  · unfold glueballMassGeV glueballMassGeVQ; norm_num

/-- 1155D Jacobian determinant of gauge-gap convergence parameter `rho`. -/
noncomputable def jacobianDet1155D (rho : ℝ) : ℝ :=
  ((rho + epsFloor) / (1 + epsFloor)) * gateRatio

/-- Regulated 1155D Yang-Mills mass-gap index for `rho` in `[0, 1]`. -/
noncomputable def regulatedMassGapIndex1155D (rho : ℝ) : ℝ :=
  (epsFloor + rho * jacobianDet1155D rho) / (1 + rho)

/-- 1155D HIP super-Lagrangian density on the `HamzahXcell` lattice. -/
noncomputable def superLagrangian1155D (rho gradSq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dManifold * gradSq - epsFloor * (rho ^ 2) +
    jacobianDet1155D rho * rho * (1 - rho)

/-- Coupled 4x4 block Jacobian matrix across `(GaugeField, FieldStrength, Confinement, GateLock)` channels. -/
noncomputable def blockJacobian4x4 (rho : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let base := jacobianDet1155D rho
  let cpl := (1 / 25 : ℝ) * base
  !![base, cpl, 0, 0;
     -cpl, (92 / 100 : ℝ) * base, 0, 0;
     0, 0, (84 / 100 : ℝ) * base, (1 / 50 : ℝ) * base;
     0, 0, -(1 / 50 : ℝ) * base, (76 / 100 : ℝ) * base]

theorem jacobian_det_1155d_bounded (rho : ℝ) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) :
    0 < jacobianDet1155D rho ∧ jacobianDet1155D rho < 1 := by
  obtain ⟨_, _, _, _, _, hgate, _⟩ := constants_pos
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

theorem jacobian_det_1155d_strict_mono {r1 r2 : ℝ}
    (_hr1_0 : 0 ≤ r1) (hr12 : r1 < r2) (_hr2_1 : r2 ≤ 1) :
    jacobianDet1155D r1 < jacobianDet1155D r2 := by
  obtain ⟨_, _, _, _, _, hgate, _⟩ := constants_pos
  have h1eps : 0 < 1 + epsFloor := one_add_eps_pos
  have hdiff_pos : 0 < r2 - r1 := sub_pos.mpr hr12
  have hfrac_lt : (r1 + epsFloor) / (1 + epsFloor) < (r2 + epsFloor) / (1 + epsFloor) := by
    rw [div_lt_div_iff₀ h1eps h1eps]
    nlinarith [h1eps, hdiff_pos]
  unfold jacobianDet1155D
  exact mul_lt_mul_of_pos_right hfrac_lt hgate

theorem mass_gap_index_1155d_bounded (rho : ℝ) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) :
    epsFloor / 2 ≤ regulatedMassGapIndex1155D rho ∧ regulatedMassGapIndex1155D rho < 1 := by
  obtain ⟨_, _, _, _, heps, _, _⟩ := constants_pos
  obtain ⟨hJpos, hJlt1⟩ := jacobian_det_1155d_bounded rho hrho0 hrho1
  have h1rho : 0 < 1 + rho := one_add_rho_pos hrho0
  have h_rj_le : rho * jacobianDet1155D rho ≤ rho :=
    mul_le_of_le_one_right hrho0 (le_of_lt hJlt1)
  have h_rj_nonneg : 0 ≤ rho * jacobianDet1155D rho :=
    mul_nonneg hrho0 (le_of_lt hJpos)
  have h_num_pos : 0 < epsFloor + rho * jacobianDet1155D rho := by linarith
  have h_ratio_lt_one : (epsFloor + rho * jacobianDet1155D rho) / (1 + rho) < 1 := by
    rw [div_lt_one h1rho]
    linarith
  have h_num_ge : epsFloor ≤ epsFloor + rho * jacobianDet1155D rho := by linarith
  have h_ratio_ge : epsFloor / (1 + rho) ≤ (epsFloor + rho * jacobianDet1155D rho) / (1 + rho) :=
    div_le_div_of_nonneg_right h_num_ge (le_of_lt h1rho)
  have h_1rho_le_2 : 1 + rho ≤ 2 := by linarith
  have h_half_le : epsFloor / 2 ≤ epsFloor / (1 + rho) :=
    div_le_div_of_nonneg_left (le_of_lt heps) h1rho h_1rho_le_2
  exact ⟨le_trans h_half_le h_ratio_ge, h_ratio_lt_one⟩

theorem super_lagrangian_1155d_pos (rho gradSq : ℝ)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (hgrad : (1 / 100 : ℝ) ≤ gradSq) :
    0 < superLagrangian1155D rho gradSq := by
  obtain ⟨hdm, _, _, _, heps, _, _⟩ := constants_pos
  obtain ⟨hJpos, _⟩ := jacobian_det_1155d_bounded rho hrho0 hrho1
  have h1_minus_rho : 0 ≤ 1 - rho := sub_nonneg.mpr hrho1
  have hcpl_nonneg : 0 ≤ jacobianDet1155D rho * rho * (1 - rho) := by
    have h1 : 0 ≤ jacobianDet1155D rho * rho := mul_nonneg (le_of_lt hJpos) hrho0
    exact mul_nonneg h1 h1_minus_rho
  have hkin_ge : (1 / 2 : ℝ) * dManifold * (1 / 100 : ℝ) ≤ (1 / 2 : ℝ) * dManifold * gradSq := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) * dManifold := by positivity
    exact mul_le_mul_of_nonneg_left hgrad this
  have hrho_sq_le_one : rho ^ 2 ≤ 1 := by
    nlinarith [hrho0, hrho1]
  have hv_le_eps : epsFloor * (rho ^ 2) ≤ epsFloor :=
    mul_le_of_le_one_right (le_of_lt heps) hrho_sq_le_one
  have hkin_gt_eps : epsFloor < (1 / 2 : ℝ) * dManifold * (1 / 100 : ℝ) := by
    unfold dManifold dManifoldQ epsFloor epsFloorQ
    norm_num
  unfold superLagrangian1155D
  linarith

#print axioms jacobian_det_1155d_bounded
#print axioms jacobian_det_1155d_strict_mono
#print axioms mass_gap_index_1155d_bounded
#print axioms super_lagrangian_1155d_pos

end Paradox16_YangMillsMassGap_1155D
