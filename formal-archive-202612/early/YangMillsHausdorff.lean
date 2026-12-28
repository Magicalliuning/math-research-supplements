import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Identification of the finite, positively time-damped transfer measure from
all integer translates of one strictly positive physical time. The compact
coordinate is x=exp(-τ E), so its zeroth moment is a damped mass. -/
namespace YangMillsHausdorff
open Filter Set MeasureTheory
open scoped Topology Polynomial
noncomputable section

def moment (μ : FiniteMeasure unitInterval) (n : ℕ) : ℝ :=
  ∫ x, (x:ℝ)^n ∂(μ : Measure unitInterval)

def reading (μ : FiniteMeasure unitInterval) (p : ℝ[X]) : ℝ :=
  ∫ x, p.eval (x:ℝ) ∂(μ : Measure unitInterval)

private theorem poly_int (μ : FiniteMeasure unitInterval) (p : ℝ[X]) :
    Integrable (fun x : unitInterval => p.eval (x:ℝ)) (μ : Measure unitInterval) :=
  (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem add_reading (μ : FiniteMeasure unitInterval) (p q : ℝ[X]) :
    reading μ (p+q) = reading μ p + reading μ q := by
  unfold reading
  simp_rw [Polynomial.eval_add]
  exact integral_add (poly_int μ p) (poly_int μ q)

private theorem monomial_reading (μ : FiniteMeasure unitInterval) (n : ℕ) (c : ℝ) :
    reading μ (Polynomial.monomial n c) = c * moment μ n := by
  unfold reading moment
  simp_rw [Polynomial.eval_monomial]
  exact integral_const_mul c _

theorem weak_of_moments {ι : Type*} {L : Filter ι} {ν : ι → FiniteMeasure unitInterval}
    {μ : FiniteMeasure unitInterval}
    (hm : ∀ n, Tendsto (fun i => moment (ν i) n) L (𝓝 (moment μ n))) :
    Tendsto ν L (𝓝 μ) := by
  have hp (p : ℝ[X]) : Tendsto (fun i => reading (ν i) p) L (𝓝 (reading μ p)) := by
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ => simpa only [add_reading] using h₁.add h₂
    | monomial n c => simpa only [monomial_reading] using (hm n).const_mul c
  let mass (θ : FiniteMeasure unitInterval) := (θ : Measure unitInterval).real univ
  have m0 (θ : FiniteMeasure unitInterval) : moment θ 0 = mass θ := by simp [moment,mass]
  have bound : ∀ᶠ i in L, mass (ν i) < mass μ + 1 := by
    have lim := hm 0
    simp_rw [m0] at lim
    exact lim.eventually_lt_const (by linarith)
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := mass μ + 1
  have hA : 0 < A := by dsimp [A,mass]; positivity
  let δ := ε/(4*A)
  have hd : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p,hpnear⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap δ hd
  have near (x : unitInterval) : ‖p.eval (x:ℝ) - f x‖ ≤ δ :=
    ((p.toContinuousMapOn _ - f.toContinuousMap).norm_coe_le_norm x).trans hpnear.le
  have err (θ : FiniteMeasure unitInterval) :
      dist (reading θ p) (∫ x, f x ∂(θ : Measure unitInterval)) ≤ δ * mass θ := by
    rw [Real.dist_eq,← Real.norm_eq_abs]
    unfold reading
    rw [← integral_sub (poly_int θ p) (f.continuous.integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact)]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall near)
  have small : δ * A = ε/4 := by dsimp [δ]; field_simp
  filter_upwards [bound, Metric.tendsto_nhds.mp (hp p) (ε/4) (by positivity)] with i hi hpi
  have e₁ := (err (ν i)).trans (mul_le_mul_of_nonneg_left hi.le hd.le)
  have e₂ := (err μ).trans (mul_le_mul_of_nonneg_left (by dsimp [A]; linarith : mass μ ≤ A) hd.le)
  rw [small] at e₁ e₂
  rw [dist_comm (reading (ν i) p)] at e₁
  exact (dist_triangle4 _ (reading (ν i) p) (reading μ p) _).trans_lt (by linarith)

theorem weak_iff_moments {ι : Type*} {L : Filter ι}
    {ν : ι → FiniteMeasure unitInterval} {μ : FiniteMeasure unitInterval} :
    Tendsto ν L (𝓝 μ) ↔ ∀ n, Tendsto (fun i => moment (ν i) n) L (𝓝 (moment μ n)) := by
  refine ⟨fun h n => ?_, weak_of_moments⟩
  let f : C(unitInterval,ℝ) := ⟨fun x => (x:ℝ)^n, continuous_subtype_val.pow n⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (BoundedContinuousFunction.mkOfCompact f)

end
end YangMillsHausdorff
