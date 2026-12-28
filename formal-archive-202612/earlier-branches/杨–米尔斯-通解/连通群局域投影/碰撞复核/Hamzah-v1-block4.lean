import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option linter.unusedVariables true

namespace Paradox16_YangMills_CrossLanguage_Bridge

structure HIPParams where
  d_manifold : ℚ
  d_layer : ℚ
  gates : ℚ
  hd : 0 < d_manifold
  hg : 0 < gates
  hgl : gates < d_layer

def hip1155Instance : HIPParams where
  d_manifold := 1155
  d_layer := 165
  gates := 7
  hd := by norm_num
  hg := by norm_num
  hgl := by norm_num

def epsFloorQ (p : HIPParams) : ℚ := p.d_manifold / (10 ^ 23)
def gateRatioQ (p : HIPParams) : ℚ := (p.d_layer - p.gates) / (p.d_layer + p.gates)
def jacobianDetQ (p : HIPParams) (rho : ℚ) : ℚ :=
  ((rho + epsFloorQ p) / (1 + epsFloorQ p)) * gateRatioQ p
def regulatedGapQ (p : HIPParams) (rho : ℚ) : ℚ :=
  (epsFloorQ p + rho * jacobianDetQ p rho) / (1 + rho)

def blockDet4x4Q (p : HIPParams) (rho : ℚ) : ℚ :=
  let b := jacobianDetQ p rho
  let c := (1 / 25 : ℚ) * b
  let det_gauge_field := b * ((92 / 100 : ℚ) * b) - c * (-c)
  let det_confinement_gate := ((84 / 100 : ℚ) * b) * ((76 / 100 : ℚ) * b) - ((1 / 50 : ℚ) * b) * (-(1 / 50 : ℚ) * b)
  det_gauge_field * det_confinement_gate

noncomputable def epsFloorR (p : HIPParams) : ℝ := (epsFloorQ p : ℝ)
noncomputable def gateRatioR (p : HIPParams) : ℝ := (gateRatioQ p : ℝ)

noncomputable def jacobianDetR (p : HIPParams) (rho : ℝ) : ℝ :=
  ((rho + epsFloorR p) / (1 + epsFloorR p)) * gateRatioR p

noncomputable def regulatedGapR (p : HIPParams) (rho : ℝ) : ℝ :=
  (epsFloorR p + rho * jacobianDetR p rho) / (1 + rho)

theorem rational_real_gap_bridge (p : HIPParams) (rho : ℚ) :
    (regulatedGapQ p rho : ℝ) = regulatedGapR p (rho : ℝ) := by
  unfold regulatedGapQ regulatedGapR jacobianDetQ jacobianDetR epsFloorQ epsFloorR gateRatioQ gateRatioR
  push_cast
  rfl

theorem generalized_gap_index_bounded (p : HIPParams) {rho : ℚ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) :
    0 < regulatedGapQ p rho ∧ regulatedGapQ p rho < 1 := by
  have heps_pos : 0 < epsFloorQ p := by
    unfold epsFloorQ
    have : (0 : ℚ) < 10 ^ 23 := by norm_num
    exact div_pos p.hd this
  have h1eps : 0 < 1 + epsFloorQ p := by linarith
  have hgate_pos : 0 < gateRatioQ p := by
    unfold gateRatioQ
    have hnum : 0 < p.d_layer - p.gates := sub_pos.mpr p.hgl
    have hden : 0 < p.d_layer + p.gates := by linarith [p.hg, p.hgl]
    exact div_pos hnum hden
  have hgate_lt1 : gateRatioQ p < 1 := by
    unfold gateRatioQ
    have hden : 0 < p.d_layer + p.gates := by linarith [p.hg, p.hgl]
    rw [div_lt_one hden]
    linarith [p.hg]
  have hfrac_pos : 0 < (rho + epsFloorQ p) / (1 + epsFloorQ p) :=
    div_pos (by linarith) h1eps
  have hfrac_le1 : (rho + epsFloorQ p) / (1 + epsFloorQ p) ≤ 1 := by
    rw [div_le_one h1eps]
    linarith
  have hJ_pos : 0 < jacobianDetQ p rho := mul_pos hfrac_pos hgate_pos
  have hJ_lt1 : jacobianDetQ p rho < 1 := by
    calc jacobianDetQ p rho
        = ((rho + epsFloorQ p) / (1 + epsFloorQ p)) * gateRatioQ p := rfl
      _ ≤ 1 * gateRatioQ p := mul_le_mul_of_nonneg_right hfrac_le1 (le_of_lt hgate_pos)
      _ = gateRatioQ p := one_mul _
      _ < 1 := hgate_lt1
  have h1rho : 0 < 1 + rho := by linarith
  have hrj_le : rho * jacobianDetQ p rho ≤ rho :=
    mul_le_of_le_one_right hrho0 (le_of_lt hJ_lt1)
  have hrj_nonneg : 0 ≤ rho * jacobianDetQ p rho :=
    mul_nonneg hrho0 (le_of_lt hJ_pos)
  have hnum_pos : 0 < epsFloorQ p + rho * jacobianDetQ p rho := by linarith
  have hratio_pos : 0 < (epsFloorQ p + rho * jacobianDetQ p rho) / (1 + rho) :=
    div_pos hnum_pos h1rho
  have hratio_lt1 : (epsFloorQ p + rho * jacobianDetQ p rho) / (1 + rho) < 1 := by
    rw [div_lt_one h1rho]
    linarith
  exact ⟨hratio_pos, hratio_lt1⟩

theorem cpp_block_det_4x4_pos (p : HIPParams) {rho : ℚ}
    (hrho0 : 0 ≤ rho) (_hrho1 : rho ≤ 1) :
    0 < blockDet4x4Q p rho := by
  have heps_pos : 0 < epsFloorQ p := by
    unfold epsFloorQ
    have : (0 : ℚ) < 10 ^ 23 := by norm_num
    exact div_pos p.hd this
  have h1eps : 0 < 1 + epsFloorQ p := by linarith
  have hgate_pos : 0 < gateRatioQ p := by
    unfold gateRatioQ
    exact div_pos (sub_pos.mpr p.hgl) (by linarith [p.hg, p.hgl])
  have hJ_pos : 0 < jacobianDetQ p rho :=
    mul_pos (div_pos (by linarith) h1eps) hgate_pos
  unfold blockDet4x4Q
  dsimp only
  have h_gauge_pos : 0 < jacobianDetQ p rho * ((92 / 100 : ℚ) * jacobianDetQ p rho) -
      ((1 / 25 : ℚ) * jacobianDetQ p rho) * (-((1 / 25 : ℚ) * jacobianDetQ p rho)) := by
    have h_eq : jacobianDetQ p rho * ((92 / 100 : ℚ) * jacobianDetQ p rho) -
        ((1 / 25 : ℚ) * jacobianDetQ p rho) * (-((1 / 25 : ℚ) * jacobianDetQ p rho)) =
        (9216 / 10000 : ℚ) * (jacobianDetQ p rho ^ 2) := by ring
    rw [h_eq]
    positivity
  have h_conf_pos : 0 < (((84 / 100 : ℚ) * jacobianDetQ p rho) * ((76 / 100 : ℚ) * jacobianDetQ p rho) -
      ((1 / 50 : ℚ) * jacobianDetQ p rho) * (-((1 / 50 : ℚ) * jacobianDetQ p rho))) := by
    have h_eq : (((84 / 100 : ℚ) * jacobianDetQ p rho) * ((76 / 100 : ℚ) * jacobianDetQ p rho) -
        ((1 / 50 : ℚ) * jacobianDetQ p rho) * (-((1 / 50 : ℚ) * jacobianDetQ p rho))) =
        (6388 / 10000 : ℚ) * (jacobianDetQ p rho ^ 2) := by ring
    rw [h_eq]
    positivity
  exact mul_pos h_gauge_pos h_conf_pos

#print axioms rational_real_gap_bridge
#print axioms generalized_gap_index_bounded
#print axioms cpp_block_det_4x4_pos

end Paradox16_YangMills_CrossLanguage_Bridge
