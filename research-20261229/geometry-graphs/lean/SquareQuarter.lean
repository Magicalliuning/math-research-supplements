import SquarePartners
import EmpiricalCoupling

/-! Push the four rows through an affine image and use the original
empirical-law theorem. The prescribed law is reflected about the centre. -/
noncomputable section
open Set MeasureTheory OMA.S_finance_convex_body_complete_mixability
open scoped ENNReal
namespace SquareFan
variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def quarter (L : Plane →L[ℝ] E d) (b : E d) (μ : Measure Plane) : Measure (E d) :=
  let U := uniformQ.map (fun y => b + L y)
  (4 : ℝ≥0∞)⁻¹ • (μ.map (fun y => b - L y) + U + U + U)

theorem square_quarter (L : Plane →L[ℝ] E d) (b : E d) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, x ∈ Q) (h₁ : (∫ x, x.1 ∂μ) = 0)
    (h₂ : (∫ x, x.2 ∂μ) = 0) : CompletelyMixable 4 (quarter L b μ) := by
  obtain ⟨π,hπ,hz,hm⟩ := three_partners μ hs h₁ h₂
  let f := fun i : Fin 4 => fun x : Plane => if i=0 then b - L x else b + L x
  let pack := fun v : Fin 4 → Plane => fun i : Fin 4 => f i (v i)
  have hf (i : Fin 4) : Measurable (f i) := by
    by_cases h : i=0 <;> simp only [f,h,if_true,if_false] <;> fun_prop
  have hp : Measurable pack := measurable_pi_lambda _ fun i =>
    (hf i).comp (measurable_pi_apply i)
  have he (i : Fin 4) : (π.map pack).map (fun v => v i) = (law μ i).map (f i) := by
    rw [Measure.map_map (measurable_pi_apply _) hp,← hm,
      Measure.map_map (hf i) (measurable_pi_apply _)]
    rfl
  apply (average_iff (by decide : 0 < 4) _).mpr
  refine ⟨π.map pack,Measure.isProbabilityMeasure_map hp.aemeasurable,?_,
    b+b+b+b,?_⟩
  · rw [entryLaw,Fin.sum_univ_four,he,he,he,he]
    norm_num [quarter,law,f]
    rfl
  · apply (ae_map_iff (μ := π) hp.aemeasurable
      (isClosed_eq (by fun_prop : Continuous (fun v : Fin 4 → E d => ∑ i, v i))
        (continuous_const (y := b+b+b+b))).measurableSet).mpr
    filter_upwards [hz] with v hv
    rw [Fin.sum_univ_four]
    change (b-L (v 0))+(b+L (v 1))+(b+L (v 2))+(b+L (v 3)) = _
    rw [← hv.2,map_add,map_add]
    abel

#print axioms square_quarter
end SquareFan
