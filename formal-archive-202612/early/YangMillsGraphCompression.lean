import Mathlib
import YangMillsInteriorWindows
import YangMillsWilsonBandScaling

namespace YangMillsGraphCompression
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Any bounded relative kernel error is a uniform quadratic form error in
the true one-time probability norm. No pointwise bound on f is imposed. -/
theorem relative_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (q : X × X → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (sq : Integrable (fun x => (f x)^2) μ)
    (iq : Integrable q (μ.prod μ))
    (bd : ∀ᵐ x ∂μ.prod μ, |q x| ≤ η * (|f x.1| * |f x.2|)) :
    |∫ x, q x ∂μ.prod μ| ≤ η * ∫ x, (f x)^2 ∂μ := by
  have i₁ : Integrable (fun x : X × X => (f x.1)^2) (μ.prod μ) := sq.comp_fst μ
  have i₂ : Integrable (fun x : X × X => (f x.2)^2) (μ.prod μ) := sq.comp_snd μ
  have comp := integral_mono_ae iq.abs ((i₁.add i₂).const_mul (η/2)) (bd.mono (fun x hx => by
    change |q x| ≤ η/2 * ((f x.1)^2+(f x.2)^2)
    have am : 2 * (|f x.1| * |f x.2|) ≤ (f x.1)^2 + (f x.2)^2 := by
      nlinarith [sq_nonneg (|f x.1|-|f x.2|),sq_abs (f x.1),sq_abs (f x.2)]
    nlinarith only [hx,mul_le_mul_of_nonneg_left am hη]))
  change (∫ x, |q x| ∂μ.prod μ) ≤ ∫ x : X × X, η/2*((f x.1)^2+(f x.2)^2) ∂μ.prod μ at comp
  rw [integral_const_mul,integral_add i₁ i₂,integral_fun_fst (fun x => (f x)^2),integral_fun_snd (fun x => (f x)^2)] at comp
  simp at comp
  exact abs_integral_le_integral_abs.trans (by linarith only [comp])

/-- Relative heat comparison with the compact chart, including its mixed
terms. The space of tests may change with the cutoff. -/
theorem chart_quadratic_error {X : Type*} [SeminormedAddCommGroup X] (v u : X)
    {δ : ℝ} (close : ‖v-u‖ ≤ δ) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    |‖v‖^2-‖u‖^2| ≤ 2*δ := by
  have near := (abs_norm_sub_norm_le v u).trans close
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have size : ‖v‖+‖u‖ ≤ 2 := by linarith
  nlinarith only [mul_le_mul near size (add_nonneg (norm_nonneg _) (norm_nonneg _))
    ((abs_nonneg _).trans near)]

/-- No invariant linear mode: every squared coefficient of degree at least
two contracts by at most κ², irrespective of the number of modes. -/
theorem higher_chaos_bound {ι : Type*} (s : Finset ι) (weight corr : ι → ℝ)
    (degree : ι → ℕ) {κ : ℝ} (hκ : 0≤κ) (hk : κ≤1)
    (pos : ∀ i ∈ s, 0≤weight i) (noLinear : ∀ i ∈ s, 2≤degree i)
    (kernel : ∀ i ∈ s, |corr i|≤κ^degree i) :
    |∑ i ∈ s, weight i*corr i| ≤ κ^2 * ∑ i ∈ s, weight i := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (pos i hi),mul_comm (κ^2)]
  exact mul_le_mul_of_nonneg_left ((kernel i hi).trans
    (pow_le_pow_of_le_one hκ hk (noLinear i hi))) (pos i hi)

/-- A common moving test may vary arbitrarily; its one scalar leading
coefficient can be extracted before identifying all its tilted moments. -/
theorem moving_test_limit (ν : ℕ → FiniteMeasure unitInterval) (μ : FiniteMeasure unitInterval)
    (a : ℕ → ℝ) {k : ℝ} (coeff : Tendsto a atTop (𝓝 k))
    (err : ∀ n : ℕ, Tendsto (fun i => YangMillsHausdorff.moment (ν i) n -
      a i/((n:ℝ)+1)^8) atTop (𝓝 0))
    (shape : ∀ n : ℕ, YangMillsHausdorff.moment μ n = k/((n:ℝ)+1)^8) :
    Tendsto ν atTop (𝓝 μ) := by
  apply YangMillsHausdorff.weak_of_moments
  intro n
  rw [shape]
  have h := (err n).add (coeff.div_const (((n:ℝ)+1)^8))
  change Tendsto (fun i => (YangMillsHausdorff.moment (ν i) n -
    a i/((n:ℝ)+1)^8) + a i/((n:ℝ)+1)^8) atTop (𝓝 (0+k/((n:ℝ)+1)^8)) at h
  simpa only [sub_add_cancel,zero_add] using h

end
end YangMillsGraphCompression
