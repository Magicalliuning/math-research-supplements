import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option linter.unusedVariables true

namespace Paradox16_YangMills_CrossLanguage_Lock_Bridge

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
def muToRhoQ (mu : ℚ) : ℚ := 1 - |1 - mu|

def jacobianDetQ (p : HIPParams) (rho : ℚ) : ℚ :=
  ((rho + epsFloorQ p) / (1 + epsFloorQ p)) * gateRatioQ p

def gapLockActionQ (p : HIPParams) (mu gapErr : ℚ) : ℚ :=
  let rho := muToRhoQ mu
  (1 - rho) ^ 2 + jacobianDetQ p rho * gapErr

def blockDet4x4Q (p : HIPParams) (rho : ℚ) : ℚ :=
  let b := jacobianDetQ p rho
  let c := (1 / 25 : ℚ) * b
  let det_gauge_field := b * ((92 / 100 : ℚ) * b) - c * (-c)
  let det_confinement_gate := ((84 / 100 : ℚ) * b) * ((76 / 100 : ℚ) * b) - ((1 / 50 : ℚ) * b) * (-(1 / 50 : ℚ) * b)
  det_gauge_field * det_confinement_gate

noncomputable def epsFloorR (p : HIPParams) : ℝ := (epsFloorQ p : ℝ)
noncomputable def gateRatioR (p : HIPParams) : ℝ := (gateRatioQ p : ℝ)
noncomputable def muToRhoR (mu : ℝ) : ℝ := 1 - |1 - mu|

noncomputable def jacobianDetR (p : HIPParams) (rho : ℝ) : ℝ :=
  ((rho + epsFloorR p) / (1 + epsFloorR p)) * gateRatioR p

noncomputable def gapLockActionR (p : HIPParams) (mu gapErr : ℝ) : ℝ :=
  let rho := muToRhoR mu
  (1 - rho) ^ 2 + jacobianDetR p rho * gapErr

theorem rational_real_mu_bridge (mu : ℚ) :
    (muToRhoQ mu : ℝ) = muToRhoR (mu : ℝ) := by
  unfold muToRhoQ muToRhoR
  push_cast
  rfl

theorem rational_real_gap_action_bridge (p : HIPParams) (mu gapErr : ℚ) :
    (gapLockActionQ p mu gapErr : ℝ) = gapLockActionR p (mu : ℝ) (gapErr : ℝ) := by
  unfold gapLockActionQ gapLockActionR
  dsimp only
  rw [← rational_real_mu_bridge]
  unfold jacobianDetQ jacobianDetR epsFloorQ epsFloorR gateRatioQ gateRatioR
  push_cast
  rfl

lemma muToRhoQ_bounds {mu : ℚ} (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1) :
    0 ≤ muToRhoQ mu ∧ muToRhoQ mu ≤ 1 := by
  unfold muToRhoQ
  have habs_nonneg : 0 ≤ |1 - mu| := abs_nonneg _
  have habs_le : |1 - mu| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  constructor <;> linarith

lemma jacobianDetQ_pos (p : HIPParams) {rho : ℚ} (hrho0 : 0 ≤ rho) :
    0 < jacobianDetQ p rho := by
  have heps_pos : 0 < epsFloorQ p := by
    unfold epsFloorQ
    have : (0 : ℚ) < 10 ^ 23 := by norm_num
    exact div_pos p.hd this
  have h1eps : 0 < 1 + epsFloorQ p := by linarith
  have hgate_pos : 0 < gateRatioQ p := by
    unfold gateRatioQ
    exact div_pos (sub_pos.mpr p.hgl) (by linarith [p.hg, p.hgl])
  unfold jacobianDetQ
  exact mul_pos (div_pos (by linarith) h1eps) hgate_pos

theorem generalized_gap_lock_iff (p : HIPParams) {mu gapErr : ℚ}
    (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1) (hc : 0 ≤ gapErr) :
    gapLockActionQ p mu gapErr = 0 ↔ (gapErr = 0 ∧ mu = 1) := by
  obtain ⟨hr0, _⟩ := muToRhoQ_bounds hm0 hm1
  have hJpos : 0 < jacobianDetQ p (muToRhoQ mu) := jacobianDetQ_pos p hr0
  unfold gapLockActionQ
  dsimp only
  constructor
  · intro hzero
    have hsq : 0 ≤ (1 - muToRhoQ mu) ^ 2 := sq_nonneg _
    have hprod : 0 ≤ jacobianDetQ p (muToRhoQ mu) * gapErr :=
      mul_nonneg (le_of_lt hJpos) hc
    have hsq_zero : (1 - muToRhoQ mu) ^ 2 = 0 := by linarith
    have hprod_zero : jacobianDetQ p (muToRhoQ mu) * gapErr = 0 := by linarith
    have h1_minus_rho : 1 - muToRhoQ mu = 0 := sq_eq_zero_iff.mp hsq_zero
    have hrho_one : muToRhoQ mu = 1 := by linarith
    have habs_zero : |1 - mu| = 0 := by
      unfold muToRhoQ at hrho_one
      linarith
    have hmu_one : mu = 1 := by linarith [abs_eq_zero.mp habs_zero]
    have hJ_ne : jacobianDetQ p (muToRhoQ mu) ≠ 0 := ne_of_gt hJpos
    have hc_zero : gapErr = 0 := (mul_eq_zero.mp hprod_zero).resolve_left hJ_ne
    exact ⟨hc_zero, hmu_one⟩
  · rintro ⟨hc_zero, hmu_one⟩
    have hrho_one : muToRhoQ mu = 1 := by
      unfold muToRhoQ
      rw [hmu_one]
      norm_num
    rw [hrho_one, hc_zero]
    ring

theorem cpp_block_det_4x4_pos (p : HIPParams) {rho : ℚ}
    (hrho0 : 0 ≤ rho) (_hrho1 : rho ≤ 1) :
    0 < blockDet4x4Q p rho := by
  have hJ_pos : 0 < jacobianDetQ p rho := jacobianDetQ_pos p hrho0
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

#print axioms rational_real_mu_bridge
#print axioms rational_real_gap_action_bridge
#print axioms generalized_gap_lock_iff
#print axioms cpp_block_det_4x4_pos

end Paradox16_YangMills_CrossLanguage_Lock_Bridge
