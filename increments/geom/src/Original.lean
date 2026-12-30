import ConeBase

/- The three problem definitions are from statement fb61d0ccf836f8178ab660908eee1d3d68f49f6c.
ConeBase already defines uniformOn and IsConvexBody verbatim.
The expectation argument is from Quadrature.lean. -/

namespace OMA.S_finance_convex_body_complete_mixability
open MeasureTheory

/-- `ν` is `n`-completely mixable: some coupling of `n` copies of `ν` has an a.s. constant sum. -/
def CompletelyMixable {d : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
    (∀ i, μ.map (fun x => x i) = ν) ∧
    ∃ s : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂μ, ∑ i, x i = s

theorem forced_sum {d n : ℕ} {ν : Measure (V d)}
    (hi : Integrable (fun x => x) ν)
    {μ : Measure (Fin n → V d)} [IsProbabilityMeasure μ]
    (hm : ∀ i, μ.map (fun x => x i) = ν)
    {s : V d} (hs : ∀ᵐ x ∂μ, ∑ i, x i = s) :
    s = n • ∫ x, x ∂ν := by
  have hj (i : Fin n) : Integrable (fun x => x) (μ.map (fun y => y i)) := by
    rw [hm]
    exact hi
  have hk (i : Fin n) : Integrable (fun x => x i) μ :=
    (integrable_map_measure (hj i).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp (hj i)
  have he (i : Fin n) : (∫ x, x i ∂μ) = ∫ x, x ∂ν := by
    rw [← hm i]
    exact (integral_map (μ := μ) (φ := fun x : Fin n → V d => x i) (f := fun x => x)
      (measurable_pi_apply i).aemeasurable (hj i).aestronglyMeasurable).symm
  have hs' : (∫ x, ∑ i, x i ∂μ) = ∫ _x, s ∂μ := integral_congr_ae hs
  rw [integral_finsetSum _ (fun i _ => hk i), integral_const, probReal_univ, one_smul] at hs'
  simpa only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hs'.symm

end OMA.S_finance_convex_body_complete_mixability
