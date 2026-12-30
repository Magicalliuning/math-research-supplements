import YangMillsDampedWindows
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The real-time characteristic function of an unselected spectral measure
determines its measurable phase mixture. A common upper bound on the mass
is required for each fixed word, not uniformly over all cyclic words. -/
namespace YangMillsSpectralBarycenter
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

def phaseKernel (ν : X → Measure V) (hm : Measurable ν) : Kernel X V := ⟨ν,hm⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopology V] [BorelSpace V] in
theorem bounded_kernel (ν : X → Measure V) (hm : Measurable ν) (M : ℝ≥0)
    (bound : ∀ i, ν i univ ≤ (M : ℝ≥0∞)) : IsFiniteKernel (phaseKernel ν hm) :=
  ⟨(M : ℝ≥0∞),ENNReal.coe_lt_top,bound⟩

private theorem integral_mixture {A B W : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ρ : Measure A) [IsFiniteMeasure ρ]
    (K : Kernel A B) [IsFiniteKernel K] (f : B → W) (hf : Integrable f (K ∘ₘ ρ)) :
    (∫ p, f p ∂(K ∘ₘ ρ)) = ∫ i, (∫ p, f p ∂K i) ∂ρ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ProbabilityTheory.Kernel.integral_comp hf

/-- Translation characteristic functions determine the full spectral measure
of the mixture, including the zero-energy atom. -/
theorem mixture_eq_of_charFun (ρ : Measure X) [IsFiniteMeasure ρ]
    (K : Kernel X V) [IsFiniteKernel K] (μ : Measure V) [IsFiniteMeasure μ]
    (h : ∀ p, charFun μ p = ∫ i, charFun (K i) p ∂ρ) : μ = K ∘ₘ ρ := by
  apply Measure.ext_of_charFun
  funext p
  rw [h]
  symm
  simp_rw [charFun_apply]
  apply integral_mixture
  apply (integrable_const (1 : ℝ)).mono'
  · fun_prop
  · filter_upwards with x
    simp

/-- A bounded Borel observable of a spectral measure with the prescribed
translation characteristic functions has the expected phase average. -/
theorem observable_eq_of_charFun (ρ : Measure X) [IsFiniteMeasure ρ]
    (K : Kernel X V) [IsFiniteKernel K] (μ : Measure V) [IsFiniteMeasure μ]
    (h : ∀ p, charFun μ p = ∫ i, charFun (K i) p ∂ρ)
    (f : V → ℝ) (hf : Measurable f) (M : ℝ) (bound : ∀ x, ‖f x‖ ≤ M) :
    (∫ p, f p ∂μ) = ∫ i, (∫ p, f p ∂K i) ∂ρ := by
  rw [mixture_eq_of_charFun ρ K μ h]
  apply integral_mixture
  exact (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall bound)

/-- Exact open-window mass formula for the underlying measure; the phase
family is measurable and its masses are allowed to depend on the word. -/
theorem window_mass_of_charFun (ρ : Measure X) [IsFiniteMeasure ρ]
    (K : Kernel X V) [IsFiniteKernel K] (μ : Measure V) [IsFiniteMeasure μ]
    (h : ∀ p, charFun μ p = ∫ i, charFun (K i) p ∂ρ) {S : Set V} (hS : MeasurableSet S) :
    μ S = ∫⁻ i, K i S ∂ρ := by
  rw [mixture_eq_of_charFun ρ K μ h]
  exact Measure.bind_apply hS K.aemeasurable

/-- Positive energy gives a uniform bound by one at each physical heat time.
The formula applies to the full unselected spectrum for any time coordinate. -/
theorem heat_of_charFun (ρ : Measure X) [IsFiniteMeasure ρ]
    (K : Kernel X V) [IsFiniteKernel K] (μ : Measure V) [IsFiniteMeasure μ]
    (h : ∀ p, charFun μ p = ∫ i, charFun (K i) p ∂ρ)
    (E : V → ℝ) (hE : Measurable E)
    (positive : ∀ᵐ i ∂ρ, ∀ᵐ p ∂K i, 0 ≤ E p) (s : ℝ) (hs : 0 ≤ s) :
    (∫ p, Real.exp (-(s*E p)) ∂μ) = ∫ i, (∫ p, Real.exp (-(s*E p)) ∂K i) ∂ρ := by
  have hm : MeasurableSet {p | 0 ≤ E p} := measurableSet_le measurable_const hE
  have hu : ∀ᵐ p ∂μ, 0 ≤ E p := by
    rw [mixture_eq_of_charFun ρ K μ h]
    exact Measure.ae_comp_of_ae_ae hm positive
  let f (p : V) := Real.exp (-(s*max (E p) 0))
  have cut {ξ : Measure V} (hn : ∀ᵐ p ∂ξ, 0 ≤ E p) :
      (∫ p, f p ∂ξ) = ∫ p, Real.exp (-(s*E p)) ∂ξ := by
    apply integral_congr_ae
    filter_upwards [hn] with p hp
    simp only [f,max_eq_left hp]
  have eq := observable_eq_of_charFun ρ K μ h f
    (Real.measurable_exp.comp (measurable_const.mul (hE.max measurable_const)).neg) 1 (fun p => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (le_max_right ..))))
  rw [← cut hu,eq]
  exact integral_congr_ae (positive.mono fun _ hi => cut hi)

/-- The energy marginal of a finite spacetime measure. -/
def energyMarginal (E : V → ℝ) (ξ : Measure V) [IsFiniteMeasure ξ] : FiniteMeasure ℝ :=
  ⟨ξ.map E, inferInstance⟩

/-- The unselected energy marginal and all phase energy marginals have the
required heat-moment barycenter at every common physical time. -/
theorem encoded_moment_of_charFun (ρ : Measure X) [IsFiniteMeasure ρ]
    (K : Kernel X V) [IsFiniteKernel K] (μ : Measure V) [IsFiniteMeasure μ]
    (h : ∀ p, charFun μ p = ∫ i, charFun (K i) p ∂ρ)
    (E : V → ℝ) (hE : Measurable E)
    (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (n : ℕ) :
    (∫ x : unitInterval, (x : ℝ)^n ∂(YangMillsDampedWindows.encoded t τ ht hτ
      (energyMarginal E μ) : Measure unitInterval)) =
      ∫ i, (∫ x : unitInterval, (x : ℝ)^n ∂(YangMillsDampedWindows.encoded t τ ht hτ
        (energyMarginal E (K i)) : Measure unitInterval)) ∂ρ := by
  let s := t + (n : ℝ)*τ
  have hs : 0 ≤ s := add_nonneg ht (mul_nonneg (Nat.cast_nonneg _) hτ)
  let q (x : ℝ) := Real.exp (-(s*max x 0))
  have cq : Continuous q := Real.continuous_exp.comp (continuous_const.mul
    (continuous_id.max continuous_const)).neg
  have mom (ξ : Measure V) [IsFiniteMeasure ξ] :
      (∫ x : unitInterval, (x : ℝ)^n ∂(YangMillsDampedWindows.encoded t τ ht hτ
        (energyMarginal E ξ) : Measure unitInterval)) =
        ∫ p, q (E p) ∂ξ := by
    rw [YangMillsDampedWindows.moment_encoded]
    change (∫ x, q x ∂ξ.map E) = _
    exact integral_map hE.aemeasurable cq.aestronglyMeasurable
  rw [mom μ]
  simp_rw [mom (K _)]
  apply observable_eq_of_charFun ρ K μ h _ (cq.measurable.comp hE) 1
  intro x
  change ‖Real.exp (-(s * max (E x) 0))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (le_max_right ..)))

end
end YangMillsSpectralBarycenter
#print axioms YangMillsSpectralBarycenter.bounded_kernel
#print axioms YangMillsSpectralBarycenter.mixture_eq_of_charFun
#print axioms YangMillsSpectralBarycenter.observable_eq_of_charFun
#print axioms YangMillsSpectralBarycenter.window_mass_of_charFun
#print axioms YangMillsSpectralBarycenter.heat_of_charFun
#print axioms YangMillsSpectralBarycenter.encoded_moment_of_charFun
