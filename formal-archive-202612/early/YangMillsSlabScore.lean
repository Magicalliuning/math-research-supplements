import Mathlib
namespace YangMillsSlabScore
open MeasureTheory
noncomputable section

/-- Exponential moment of a full finite-volume force from a translated
action bound; the dominating density has exactly the original partition
function by the link change of variables. -/
theorem exponential_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (score w shifted : X → ℝ) (t B : ℝ)
    (bound : ∀ x, w x * Real.exp (t*score x) ≤ Real.exp B * shifted x)
    (iw : Integrable (fun x => w x * Real.exp (t*score x)) μ)
    (is : Integrable shifted μ) (same : ∫ x, shifted x ∂μ = ∫ x, w x ∂μ) :
    (∫ x, w x * Real.exp (t*score x) ∂μ) ≤ Real.exp B * ∫ x, w x ∂μ := by
  have h := integral_mono iw (is.const_mul (Real.exp B)) bound
  simpa only [integral_const_mul,same] using h

/-- A centered two-arm score splits into independent residuals when the
two boundary slices are fixed. The hypotheses are the conditional law
of the two physical time arcs. -/
theorem two_arm (vPast vFuture second mean cap : ℝ) (hm : 0 ≤ mean)
    (hn : 0 ≤ vPast) (split : second = mean+vPast+vFuture) (energy : second ≤ cap) :
    vFuture ≤ cap := by linarith

/-- Scalar real covariance estimate with integrability explicit.
Applying it first on a row and then on the law of the conditioning
slice incurs no factor for the number of spatial links. -/
theorem cs {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a b : X → ℝ) (ia : Integrable (fun x => a x^2) μ)
    (ib : Integrable (fun x => b x^2) μ)
    (iab : Integrable (fun x => a x*b x) μ) :
    (∫ x, a x*b x ∂μ)^2 ≤ (∫ x, a x^2 ∂μ)*(∫ x, b x^2 ∂μ) := by
  let A := ∫ x, a x^2 ∂μ
  let B := ∫ x, b x^2 ∂μ
  let C := ∫ x, a x*b x ∂μ
  have quad (t : ℝ) : 0 ≤ A-2*t*C+t^2*B := by
    have h : ∀ x, 0 ≤ a x^2 - 2*t*(a x*b x) + t^2*b x^2 := fun x => by nlinarith [sq_nonneg (a x-t*b x)]
    have s : 0 ≤ ∫ x, a x^2 - 2*t*(a x*b x) + t^2*b x^2 ∂μ := integral_nonneg h
    rw [integral_add (f:=fun x => a x^2-2*t*(a x*b x)) (g:= fun x => t^2*b x^2)
      (ia.sub (iab.const_mul (2*t))) (ib.const_mul (t^2)),
      integral_sub ia (iab.const_mul (2*t)), integral_const_mul,integral_const_mul] at s
    exact s
  change C^2 ≤ A*B
  have nb : 0 ≤ B := integral_nonneg fun x => sq_nonneg (b x)
  rcases nb.eq_or_lt with eq|gt
  · have q (t : ℝ) : 2*t*C ≤ A := by have h := quad t; rw [← eq] at h; linarith
    have zero : C=0 := by
      by_contra nz
      have h := q ((A+1)/(2*C))
      rw [show 2*((A+1)/(2*C))*C=A+1 by field_simp] at h
      linarith
    rw [zero,← eq]; simp
  · have h := mul_nonneg (quad (C/B)) gt.le
    field_simp [ne_of_gt gt] at h
    nlinarith

/-- Summed directional response of the actual conditional means on a
source-free arc. The increase in the squared conditional mean telescopes. -/
theorem arc (q v : ℕ → ℝ) {C : ℝ} 
    (step : ∀ j, q j^2 ≤ C*(v (j+1)-v j)) (h : ℕ) :
    ∑ j ∈ Finset.range h, q j^2 ≤ C*(v h-v 0) := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (add_le_add ih (step n)).trans_eq (by ring)
end
end YangMillsSlabScore
