import YangMillsMagneticCut
import YangMillsMagneticBudget
import YangMillsMagneticMasks
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exponential tails for actual Wilson plaquette sums, given their exponential moment.
No independence of marked faces or time layers is required. -/
namespace YangMillsLargeField
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPlaquette YangMillsWilsonLink MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def sumCost (U : Configuration g l) (S : Finset (Face l)) := ∑ p ∈ S, cost U p

theorem hot_set (C : WilsonFamily g) {β K γ : ℝ} (hβ : 0 ≤ β) (S : Finset (Face l))
    (moment : ∫ U, Real.exp (β*sumCost U S/8) ∂wilsonLaw g l β C.haar ≤
      Real.exp (γ*S.card/8)) :
    (wilsonLaw g l β C.haar).real {U | K*S.card ≤ β*sumCost U S} ≤
      Real.exp ((γ-K)*S.card/8) := by
  let μ := wilsonLaw g l β C.haar
  let : IsProbabilityMeasure μ := YangMillsReplica.law_probability C hβ
  let E := {U : Configuration g l | K*S.card ≤ β*sumCost U S}
  have cs : Continuous (fun U : Configuration g l => sumCost U S) := by
    unfold sumCost
    exact continuous_finsetSum _ (fun i _ => cost_cont i)
  have me : MeasurableSet E := (isClosed_le continuous_const (continuous_const.mul cs)).measurableSet
  have hi : Integrable (fun U : Configuration g l => Real.exp (β*sumCost U S/8)) μ :=
    law_int C hβ (Real.continuous_exp.comp ((continuous_const.mul cs).div_const _))
  have le : Real.exp (K*S.card/8) * μ.real E ≤ Real.exp (γ*S.card/8) := calc
    _ = ∫ _ in E, Real.exp (K*S.card/8) ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ U in E, Real.exp (β*sumCost U S/8) ∂μ := by
      apply setIntegral_mono_on (integrable_const _) hi.integrableOn me
      intro U h
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h (by norm_num))
    _ ≤ ∫ U, Real.exp (β*sumCost U S/8) ∂μ :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun U => (Real.exp_pos _).le) hi
    _ ≤ _ := moment
  change μ.real E ≤ _
  rw [mul_comm (Real.exp (K*S.card/8)) (μ.real E)] at le
  have z := (le_div_iff₀ (Real.exp_pos (K*S.card/8))).mpr le
  rwa [← Real.exp_sub,show γ*S.card/8-K*S.card/8=(γ-K)*S.card/8 by ring] at z

/-- Exact entropy bound with a surface correction using the same Haar-ball mass
v in the denominator and in the open-chain numerator. All logarithms are real. -/
theorem packing_root {L z v : ℝ} (hL : 0 < L) (hz : 0 ≤ z) {num den : ℝ}
    (hn : num ≤ (3*L^4-3*L^3)*(z+v))
    (hd : -48*L^4+(3*L^4+L^3)*v ≤ den) :
    (num-den)/(L^4/16) ≤ 768+48*z-64*v/L := by
  apply (div_le_iff₀ (by positivity)).mpr
  have eqn : (768+48*z-64*v/L)*(L^4/16) = 48*L^4+3*L^4*z-4*L^3*v := by
    field_simp
    ring
  rw [eqn]
  nlinarith [mul_nonneg (pow_nonneg hL.le 3) hz]

/-- Uniform finite sums of rooted animal bounds already suffice on any torus. -/
theorem animal_count_tail (F : Finset ℕ) (R : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hlt : q < 1) (sizes : ∀ n ∈ F, R ≤ n) :
    ∑ n ∈ F, q^n ≤ q^R / (1-q) := by
  classical
  let off (n : ℕ) := n-R
  have inj : Set.InjOn off (F : Set ℕ) := by
    intro i hi j hj he
    have := sizes i hi
    have := sizes j hj
    dsimp only [off] at he
    omega
  have eqf : ∑ n ∈ F, q^n = q^R * ∑ k ∈ F.image off, q^k := by
    rw [Finset.sum_image (fun i hi j hj h => inj hi hj h),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [← pow_add,show R+off n=n by dsimp [off]; have := sizes n hn; omega]
  rw [eqf,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq R)
  exact ((summable_geometric_of_lt_one hq hlt).sum_le_tsum _ (fun i _ => pow_nonneg hq i)).trans_eq
    (tsum_geometric_of_lt_one hq hlt)

end
end YangMillsLargeField
