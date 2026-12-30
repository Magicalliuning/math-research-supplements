import Mathlib

namespace YangMillsOddSpectrum
open MeasureTheory Finset Set
noncomputable section

/-- For a genuine periodic covariance the zero Fourier mode is nonnegative.
If only the three contact lags can be positive, total variation is at
most six times the equal-time covariance. -/
theorem signed_circle {ι : Type*} [DecidableEq ι] (S B : Finset ι) (c : ι → ℝ)
    {v : ℝ} (nv : 0 ≤ v) (hb : B.card ≤ 3) (hz : 0 ≤ ∑ i ∈ S, c i)
    (bad : ∀ i ∈ B, c i ≤ v) (away : ∀ i ∈ S, i ∉ B → c i ≤ 0) :
    ∑ i ∈ S, |c i| ≤ 6*v := by
  have card : ((S ∩ B).card : ℝ) ≤ 3 := by exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hb
  have pos : ∑ i ∈ S, max (c i) 0 ≤ 3*v := by
    rw [← Finset.sum_inter_add_sum_sdiff S B]
    have z : ∑ i ∈ S \ B, max (c i) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact max_eq_right (away i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
    rw [z,add_zero]
    calc
      _ ≤ ∑ _i ∈ S ∩ B, v := Finset.sum_le_sum fun i hi => max_le (bad i (Finset.mem_inter.mp hi).2) nv
      _ ≤ _ := by simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right card nv
  have e (x : ℝ) : |x| = 2*max x 0-x := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h]; ring
    · rw [abs_of_nonneg h,max_eq_left h]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith

/-- A bounded Fourier multiplier of a rotation-invariant Gaussian
pseudoscalar. At positive Euclidean momentum squared p it is the
contact term minus a positive mixture of massive propagators. -/
def symbol (p : ℝ) : ℝ := ∫ s in (0:ℝ)..1, p/(p+s)

theorem symbol_bounds {p : ℝ} (hp : 0 < p) : symbol p ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun s hs => div_nonneg hp.le (by linarith [hs.1])
  · have ci : ContinuousOn (fun s : ℝ => p/(p+s)) (Icc 0 1) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun s hs => ne_of_gt (by linarith [hs.1]))
    have mono := intervalIntegral.integral_mono_on (μ:=volume) (a:= (0:ℝ)) (b:=1) zero_le_one
      (ci.intervalIntegrable_of_Icc (μ:=volume) zero_le_one) (intervalIntegrable_const (c:=(1:ℝ)))
      (fun s hs => (div_le_one (by linarith [hs.1] : 0 < p+s)).mpr (by linarith [hs.1]))
    simpa [symbol] using mono

theorem propagator (p s : ℝ) (h : 0 < p+s) : p/(p+s) = 1-s/(p+s) := by
  field_simp [ne_of_gt h]
  ring

/-- A strictly positive mass-squared spectral weight on (0,u) for
every u>0. It survives the negative sign of a pseudoscalar reflection. -/
theorem shell_weight {u : ℝ} (hu : 0 < u) : 0 < ∫ s in (0:ℝ)..u, s := by
  have h := integral_id (a:=(0:ℝ)) (b:=u)
  rw [h]
  nlinarith [sq_pos_of_pos hu]

theorem subthreshold {m : ℝ} (hm : 0 < m) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ (∀ k s : ℝ, 0 ≤ k → k < u → 0 < s → s < u →
       Real.sqrt (k+s) < m) := by
  refine ⟨min 1 (m^2/2),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro k s hk ku hs su
  apply (Real.sqrt_lt' hm).mpr
  linarith [min_le_right (1:ℝ) (m^2/2)]

end
end YangMillsOddSpectrum
