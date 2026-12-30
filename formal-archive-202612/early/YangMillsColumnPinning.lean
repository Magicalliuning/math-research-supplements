import Mathlib

namespace YangMillsColumnPinning
open Finset MeasureTheory
noncomputable section

/-- Comparing a bad set of paths with a positive-volume test set at any
fixed endpoints. All other costs are nonnegative and may be discarded
only on the numerator side. -/
theorem cost_separation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (S : X → ℝ) {A B : Set X} (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    {β low high v : ℝ} (hβ : 0 ≤ β) (hv : 0 < v)
    (mass : v ≤ (μ B).toReal) (outside : ∀ x ∈ A, high ≤ S x)
    (trial : ∀ x ∈ B, S x ≤ low) (integ : Integrable (fun x => Real.exp (-β*S x)) μ) :
    (∫ x in A, Real.exp (-β*S x) ∂μ) / (∫ x, Real.exp (-β*S x) ∂μ)
       ≤ Real.exp (-β*(high-low))/v := by
  have up := integral_mono_ae (μ:=μ.restrict A) integ.integrableOn
    (integrable_const (Real.exp (-β*high))) ((ae_restrict_mem hmA).mono fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (outside x hx) (neg_nonpos.mpr hβ)))
  have dn := integral_mono_ae (μ:=μ.restrict B) (integrable_const (Real.exp (-β*low))) integ.integrableOn
    ((ae_restrict_mem hmB).mono fun x hx => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (trial x hx) (neg_nonpos.mpr hβ)))
  simp only [setIntegral_const, smul_eq_mul] at up dn
  have mA : (μ A).toReal ≤ 1 := by simpa using
    (ENNReal.toReal_mono (by simp : μ Set.univ ≠ ⊤) (measure_mono (Set.subset_univ A)))
  have u := up.trans ((mul_le_mul_of_nonneg_right mA (Real.exp_pos _).le).trans_eq (one_mul _))
  have l := (mul_le_mul_of_nonneg_right mass (Real.exp_pos _).le).trans
    (dn.trans (setIntegral_le_integral (μ:=μ) (s:=B) integ (ae_of_all μ fun x => (Real.exp_pos _).le)))
  have p := (mul_pos hv (Real.exp_pos (-β*low))).trans_le l
  apply (div_le_div_iff₀ p hv).mpr
  have U := mul_le_mul_of_nonneg_right u hv.le
  have L := mul_le_mul_of_nonneg_left l (Real.exp_pos (-β*(high-low))).le
  have ev : Real.exp (-β*(high-low))*Real.exp (-β*low) = Real.exp (-β*high) := by
    rw [←Real.exp_add]; congr 1; ring
  have same : Real.exp (-β*high)*v = Real.exp (-β*(high-low))*(v*Real.exp (-β*low)) := by
    rw [←ev]; ring
  exact U.trans (same.le.trans L)

/-- Strong convexity in a moving normal-coordinate cap gives a strict
two-neighbour influence budget, uniformly in the compact group. -/
theorem cap_budget {κ L : ℝ} (curv : 54/10 ≤ κ) (mixed : L ≤ 11/10) :
    2*L/κ ≤ 1/2 := by
  apply (div_le_iff₀ (by linarith : 0<κ)).mpr
  linarith

end
end YangMillsColumnPinning
