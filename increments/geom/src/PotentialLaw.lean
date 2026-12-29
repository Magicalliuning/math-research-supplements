import AbsolutePotential

noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Width

def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def diff (t : ℝ) (n : ℕ) (x : ℝ) := (|x-(t+eps n)|-|x-t|) / eps n
def signAt (t x : ℝ) := if x ≤ t then (1:ℝ) else -1

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma diff_le (t : ℝ) (n : ℕ) (x : ℝ) : ‖diff t n x‖ ≤ 1 := by
  rw [diff,Real.norm_eq_abs,abs_div,abs_of_pos (eps_pos n),div_le_iff₀ (eps_pos n),one_mul]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [show x-(t+eps n)-(x-t) = -eps n by ring,abs_neg,abs_of_pos (eps_pos n)]

lemma diff_lim (t x : ℝ) : Tendsto (fun n => diff t n x) atTop (𝓝 (signAt t x)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : x ≤ t
  · filter_upwards with n
    rw [signAt,if_pos h,diff,abs_of_nonpos (by linarith [eps_pos n] : x-(t+eps n) ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr h),eq_div_iff (eps_pos n).ne']
    ring
  have he : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [he.eventually_lt_const (sub_pos.mpr (lt_of_not_ge h))] with n hn
  rw [signAt,if_neg h,diff,abs_of_nonneg (by linarith : 0 ≤ x-(t+eps n)),
    abs_of_nonneg (by linarith : 0 ≤ x-t),eq_div_iff (eps_pos n).ne']
  ring

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : ℝ}

lemma pot_deriv (hm : ∀ᵐ x ∂μ, |x| ≤ B) (t : ℝ) :
    Tendsto (fun n => (pot μ (t+eps n)-pot μ t) / eps n) atTop
      (𝓝 (2 * μ.real (Iic t) - 1)) := by
  have hlim : Tendsto (fun n => ∫ x, diff t n x ∂μ) atTop (𝓝 (∫ x, signAt t x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (show Continuous (diff t n) by unfold diff; fun_prop).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (diff_le t n))
      (Eventually.of_forall (diff_lim t))
  have ht : (∫ x, signAt t x ∂μ) = 2 * μ.real (Iic t) - 1 := by
    have he : signAt t = fun x => (Iic t).indicator (fun _ => (2:ℝ)) x - 1 := by
      funext x
      by_cases h : x ≤ t
      · rw [signAt,if_pos h,indicator_of_mem (show x ∈ Iic t from h)]; norm_num
      · rw [signAt,if_neg h,indicator_of_notMem (show x ∉ Iic t from h)]; norm_num
    rw [he,integral_sub ((integrable_const _).indicator measurableSet_Iic)
      (integrable_const _),integral_indicator measurableSet_Iic,
      setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_comm]
  rw [ht] at hlim
  apply hlim.congr'
  filter_upwards with n
  rw [pot,pot,← integral_sub (abs_int hm _) (abs_int hm _),← integral_div]
  rfl

theorem pot_ext (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t, pot μ t = pot ν t) : μ = ν := by
  apply Measure.ext_of_Iic
  intro t
  have ht := pot_deriv hm t
  simp only [h] at ht
  have he := tendsto_nhds_unique ht (pot_deriv hn t)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (Iic t) = ν.real (Iic t)
  linarith

end Wang.Width
