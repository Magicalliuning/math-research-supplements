import Mathlib

namespace YangMillsMomentumGram
open Finset
noncomputable section

/-- In a momentum fiber the three orientations are vectors with a Gram
matrix. Its top eigenvalue is bounded by its trace, even with phases. -/
theorem gram_trace {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (a : I → ℂ) (v : I → E) :
    ‖∑ i, a i • v i‖^2 ≤ (∑ i, ‖a i‖^2) * ∑ i, ‖v i‖^2 := by
  have ht := norm_sum_le univ (fun i => a i • v i)
  simp only [norm_smul] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖a i‖) (fun i => ‖v i‖))

/-- Necessary and sufficient quantitative tests from the same finite
slice. The homogeneous coefficient has norm one and variance chi. -/
theorem coercivity_of_peak {Q V A c chi : ℝ} (hc : 0 ≤ c)
    (hchi : 0 < chi) (star : c*A ≤ Q) (gram : V ≤ 3*chi*A) :
    c/(3*chi)*V ≤ Q := by
  have h := mul_le_mul_of_nonneg_left gram hc
  have h2 := mul_le_mul_of_nonneg_left star (show 0≤3*chi by positivity)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [h,h2]

theorem peak_of_coercivity {Q chi upper k D : ℝ} (hk : 0<k) (hD : 0<D)
    (localUpper : Q ≤ upper) (relative : k/D*chi ≤ Q) :
    chi ≤ upper*D/k := by
  rw [div_mul_eq_mul_div] at relative
  apply (le_div_iff₀ hk).mpr
  nlinarith only [(div_le_iff₀ hD).mp (relative.trans localUpper)]

/-- Finite Haar-normalized sums. A small exceptional spectral mass
controls the number of large eigenvalues with their multiplicities. -/
theorem heavy_trace {I : Type*} [Fintype I] (bad tube : Finset I)
    (v : I → ℝ) (t cap : ℝ) (pos : ∀ i, 0 ≤ v i) (sub : bad ⊆ tube)
    (high : ∀ i∈bad, t ≤ v i) (hm : ∑ i∈tube, v i ≤ cap) :
    (bad.card:ℝ)*t ≤ cap ∧ ∑ i∈bad, v i ≤ cap := by
  have hle := (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pos i).trans hm
  constructor
  · calc
      _ = ∑ _i∈bad, t := by simp
      _ ≤ ∑ i∈bad, v i := sum_le_sum high
      _ ≤ cap := hle
  · exact hle

/-- Integrating the time susceptibility gives a bound on the set of
bad oriented couplings, with all other couplings held fixed. -/
theorem bad_parameter_measure {A : Type*} [MeasurableSpace A]
    (μ : MeasureTheory.Measure A) (chi : A → ℝ) (bad : Set A) {t cap : ℝ}
    (hbad : MeasurableSet bad) (finite : μ bad ≠ ⊤)
    (hchi : MeasureTheory.Integrable chi μ) (nonneg : ∀ x, 0 ≤ chi x)
    (badHigh : ∀ x∈bad, t ≤ chi x) (total : ∫ x, chi x ∂μ ≤ cap) :
    (μ bad).toReal*t ≤ cap := by
  classical
  have hi := (MeasureTheory.integrableOn_const (C := t) (s := bad) (μ := μ) (hs := finite)).integrable_indicator hbad
  have hle : ∀ x, bad.indicator (fun _ => t) x ≤ chi x := by
    intro x
    by_cases h : x∈bad
    · simpa [Set.indicator_of_mem h] using badHigh x h
    · simpa [Set.indicator_of_notMem h] using nonneg x
  have h := (MeasureTheory.integral_mono hi hchi hle).trans total
  simpa [MeasureTheory.integral_indicator hbad,MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def] using h

end
end YangMillsMomentumGram
