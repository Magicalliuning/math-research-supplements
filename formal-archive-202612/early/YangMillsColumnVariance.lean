import Mathlib

namespace YangMillsColumnVariance
open MeasureTheory
noncomputable section

/-- Variance is the best constant prediction error at one end of a
Wilson time collar. -/
theorem mean_square {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (m a : ℝ) (mean : ∫ x, f x ∂μ = m)
    (hi : Integrable f μ) (hs : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, (f x-m)^2 ∂μ) ≤ ∫ x, (f x-a)^2 ∂μ := by
  have eval (t : ℝ) : (∫ x, (f x-t)^2 ∂μ) = (∫ x, f x^2 ∂μ) - (2*t)*m+t^2 := by
    simp_rw [show ∀ x, (f x-t)^2 = f x^2-(2*t)*f x+t^2 by intro x; ring]
    rw [integral_add (f:=fun x => f x^2-(2*t)*f x) (g:=fun _ => t^2) (hs.sub (hi.const_mul (2*t))) (integrable_const _),
      integral_sub (f:=fun x => f x^2) (g:=fun x => (2*t)*f x) hs (hi.const_mul (2*t)),integral_const_mul,mean,integral_const]
    simp
  rw [eval,eval]
  nlinarith only [sq_nonneg (a-m)]

/-- Uses the comparison to the actual marginal product. It applies to
unbounded square-integrable observables with no lower probability cutoff. -/
theorem relative_variance {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → ℝ) (g : Y → ℝ) (hi : Integrable f μ) (hs : Integrable (fun x => f x^2) μ)
    (J R : ℝ) (hj : Integrable (fun y => ∫ x, (f x-g y)^2 ∂μ) ν)
    (coupling : (∫ y, ∫ x, (f x-g y)^2 ∂μ ∂ν) ≤ R*J) :
    (∫ x, (f x-(∫ u,f u ∂μ))^2 ∂μ) ≤ R*J := by
  have h := integral_mono (μ:=ν) (integrable_const (∫ x,(f x-(∫ u,f u ∂μ))^2 ∂μ)) hj
    (fun y => mean_square μ f _ (g y) rfl hi hs)
  simpa only [integral_const,probReal_univ,one_smul] using h.trans coupling

/-- Time reversal symmetrizes the bad slab. The energy increment is
charged once for the entire union over spatial links. -/
theorem outer_weight {u v cross diff error : ℝ} (rev : u=v)
    (expand : diff=u+v-2*cross) (bound : cross ≤ error) :
    u ≤ error+diff/2 := by linarith

/-- Local finite-time collar reconstruction after shifting the weighted
bad event to the end of the slab by one time increment. -/
theorem slab_residual {good bad loss η outer cross d e δ : ℝ}
    (split : loss ≤ good+bad) (near : good ≤ η*d)
    (rare : bad ≤ 2*outer+2*e) (weight : outer ≤ cross+δ/2) :
    loss ≤ η*d+2*cross+δ+2*e := by linarith

end
end YangMillsColumnVariance
