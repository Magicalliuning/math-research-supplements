import YangMillsCycleConditional

namespace YangMillsHaarPacking
open MeasureTheory Filter Set
open scoped BigOperators
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem translated_sum {k : ℕ} (T : Fin k → X ≃ᵐ X)
    (hT : ∀ i, MeasurePreserving (T i) μ μ) {A : Set X} (hA : MeasurableSet A)
    (disj : Pairwise fun i j => Disjoint (T i '' A) (T j '' A))
    {w : X → ℝ} (hw : Integrable w μ) (pos : ∀ x, 0 ≤ w x) :
    (∑ i, ∫ x in A, w (T i x) ∂μ) ≤ ∫ x, w x ∂μ := by
  have eqn (i : Fin k) := (hT i).setIntegral_image_emb (T i).measurableEmbedding w A
  simp_rw [← eqn]
  rw [← integral_biUnion_finset Finset.univ (fun i _ => (T i).measurableEmbedding.measurableSet_image.mpr hA)
    (fun i _ j _ hij => disj hij) (fun _ _ => hw.integrableOn)]
  exact setIntegral_le_integral hw (Eventually.of_forall pos)

/-- Integrating a pointwise paired-weight bound only needs disjointness
within each family. The two families may overlap one another. -/
theorem paired_packing {k : ℕ} (T V : Fin k → X ≃ᵐ X)
    (hT : ∀ i, MeasurePreserving (T i) μ μ) (hV : ∀ i, MeasurePreserving (V i) μ μ)
    {A : Set X} (hA : MeasurableSet A)
    (dT : Pairwise fun i j => Disjoint (T i '' A) (T j '' A))
    (dV : Pairwise fun i j => Disjoint (V i '' A) (V j '' A))
    {w : X → ℝ} (hw : Integrable w μ) (pos : ∀ x, 0 ≤ w x)
    {q : ℝ} (pair : ∀ i x, x ∈ A → 2*q*w x ≤ w (T i x)+w (V i x)) :
    (k:ℝ)*q*(∫ x in A, w x ∂μ) ≤ ∫ x, w x ∂μ := by
  have each (i : Fin k) : 2*q*(∫ x in A, w x ∂μ) ≤
      (∫ x in A, w (T i x) ∂μ)+(∫ x in A, w (V i x) ∂μ) := by
    have h₁ : Integrable (fun x => w (T i x)) μ := (hT i).integrable_comp_of_integrable hw
    have h₂ : Integrable (fun x => w (V i x)) μ := (hV i).integrable_comp_of_integrable hw
    rw [← integral_const_mul, ← integral_add h₁.integrableOn h₂.integrableOn]
    exact integral_mono_ae (hw.const_mul _).integrableOn (h₁.add h₂).integrableOn
      ((ae_restrict_iff' hA).mpr (Eventually.of_forall (pair i)))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith [translated_sum T hT hA dT hw pos, translated_sum V hV hA dV hw pos]

/-- The tilt test for a nonnegative face cost has a two-term pointwise bound. -/
theorem tilt_split (x t tRate : ℝ) (hx : 0 ≤ x) (htRate : 0 ≤ tRate) :
    Real.exp (-tRate*x) ≤ (if x ≤ t then 1 else 0) + Real.exp (-tRate*t) := by
  split_ifs with h
  · linarith [(Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htRate) hx)),
      Real.exp_pos (-tRate*t)]
  · simpa using Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge h) (neg_nonpos.mpr htRate))

theorem low_cost_tail {μ : Measure X} [IsProbabilityMeasure μ] (S : X → ℝ)
    (hS : Measurable S) (pos : ∀ x, 0 ≤ S x) {tRate : ℝ} (htRate : 0 ≤ tRate) {b k : ℝ}
    (moment : (∫ x, Real.exp (-tRate*S x) ∂μ) ≤ Real.exp (-k)) :
    (∫ x, if S x ≤ b then (1:ℝ) else 0 ∂μ) ≤ Real.exp (tRate*b-k) := by
  let f := fun x => Real.exp (-tRate*S x)
  have hf : Integrable f μ := by
    apply (integrable_const (1:ℝ)).mono' ((Real.measurable_exp.comp (measurable_const.mul hS)).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      change ‖Real.exp (-tRate*S x)‖ ≤ (1:ℝ)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htRate) (pos x))
  calc
    _ ≤ ∫ x, Real.exp (tRate*b)*f x ∂μ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun x => by
          change 0 ≤ (if S x ≤ b then (1:ℝ) else 0)
          split <;> norm_num
      · exact hf.const_mul _
      · refine Eventually.of_forall fun x => ?_
        dsimp only [f]
        split_ifs with h
        · rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith [mul_le_mul_of_nonneg_left h htRate]
        · positivity
    _ = Real.exp (tRate*b)*(∫ x, f x ∂μ) := integral_const_mul ..
    _ ≤ _ := by
      rw [sub_eq_add_neg,Real.exp_add]
      exact mul_le_mul_of_nonneg_left moment (Real.exp_pos _).le

end
end YangMillsHaarPacking
