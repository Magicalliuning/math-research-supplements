import ConeScale

/-! A cone measure is specified by its polar integral identity for all
bounded continuous tests. No smoothness or polygon hypothesis is used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace ConeRows

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Test (d : ℕ) := BoundedContinuousFunction (E d) ℝ
variable {d k : ℕ}

def value (μ : Measure (E d)) (f : Test d) (r : ℝ) := ∫ x, f (r • x) ∂μ

theorem value_cont (μ : Measure (E d)) [IsProbabilityMeasure μ] (f : Test d) :
    Continuous (value μ f) := by
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro r
    exact (show Continuous (fun x : E d => f (r • x)) by fun_prop).aestronglyMeasurable
  · exact fun r => Eventually.of_forall (fun x => f.norm_coe_le_norm (r • x))
  · exact integrable_const _
  · exact Eventually.of_forall (fun x => by fun_prop)

def Polar (μ ν : Measure (E d)) : Prop :=
  ∀ (f : Test d) (r : ℝ), r ∈ Icc (0:ℝ) 1 →
    r^d * value μ f r = ∫ t in (0:ℝ)..r, d*t^(d-1)*value ν f t

theorem Polar.scale {μ ν : Measure (E d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Polar μ ν) (hd : 0 < d) (k : ℕ) (f : Test d) (b : ℝ)
    (ht : ∀ r ∈ Ioo (0:ℝ) 1, b ≤ k * value μ f r + value ν f r) :
    b ≤ ((k:ℝ)+1) * ∫ x, f x ∂μ := by
  have hder (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => t^d * value μ f t) (d*r^(d-1)*value ν f r) r := by
    have hc : Continuous (fun t : ℝ => d*t^(d-1)*value ν f t) :=
      (show Continuous (fun t : ℝ => d*t^(d-1)) by fun_prop).mul (value_cont ν f)
    apply (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable (μ := volume) 0 r)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht'
    exact h f t (Ioo_subset_Icc_self ht')
  simpa [value] using scale_scalar hd k _ _ b (value_cont μ f) hder ht

#print axioms Polar.scale
end ConeRows
