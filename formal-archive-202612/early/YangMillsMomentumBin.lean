import Mathlib

namespace YangMillsMomentumBin
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section

def energy (s k : ℝ) : ℝ := Real.sqrt (s+k^2)

/-- Radial binning at the same physical time has a multiplicative error
independent of the invariant-mass spectrum. -/
theorem energy_lipschitz {s k l : ℝ} (hs : 0 ≤ s) :
    |energy s k-energy s l| ≤ |k-l| := by
  have hk := Real.sq_sqrt (show 0 ≤ s+k^2 by positivity)
  have hl := Real.sq_sqrt (show 0 ≤ s+l^2 by positivity)
  have normk : |k| ≤ energy s k := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs]
    linarith
  have norml : |l| ≤ energy s l := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs]
    linarith
  have plus : |k+l| ≤ energy s k+energy s l := (abs_add_le _ _).trans (add_le_add normk norml)
  have eq : |energy s k-energy s l| * (energy s k+energy s l) = |k-l| * |k+l| := by
    rw [←abs_of_nonneg (show 0 ≤ energy s k+energy s l from add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ←abs_mul,←abs_mul]
    congr 1
    unfold energy
    nlinarith only [hk,hl]
  by_cases hz : energy s k+energy s l=0
  · have h1 : energy s k=0 := by dsimp [energy] at *; linarith [Real.sqrt_nonneg (s+k^2),Real.sqrt_nonneg (s+l^2)]
    have h2 : energy s l=0 := by linarith
    simp [h1,h2]
  · have pos := lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg (s+k^2)) (Real.sqrt_nonneg (s+l^2))) (Ne.symm hz)
    exact (le_of_mul_le_mul_right (eq.trans_le (mul_le_mul_of_nonneg_left plus (abs_nonneg _))) pos)

theorem bin_lower {s k l t ε : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (bin : |k-l| ≤ ε) :
    Real.exp (-t*ε)*Real.exp (-t*energy s l) ≤ Real.exp (-t*energy s k) := by
  rw [←Real.exp_add,Real.exp_le_exp]
  have h := (abs_le.mp ((energy_lipschitz hs).trans bin)).2
  nlinarith only [mul_le_mul_of_nonneg_left h ht]

def loss (t k s : ℝ) := (1-Real.exp (-t*(energy s k-energy s 0)))/k

private theorem loss_bounds {s k t : ℝ} (hs : 0 ≤ s) (hk : 0 < k) (ht : 0 ≤ t) :
    0 ≤ loss t k s ∧ loss t k s ≤ t := by
  have mono : energy s 0 ≤ energy s k := by unfold energy; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg k]
  have hi := (abs_le.mp (energy_lipschitz (k:=k) (l:=0) hs)).2
  rw [sub_zero,abs_of_pos hk] at hi
  have slope := Real.add_one_le_exp (-t*(energy s k-energy s 0))
  constructor
  · apply div_nonneg _ hk.le
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ht (sub_nonneg.mpr mono)]))
  · apply (div_le_iff₀ hk).mpr
    nlinarith only [slope,mul_le_mul_of_nonneg_left hi ht]

private theorem loss_at (t : ℝ) (s : ℝ≥0) :
    Tendsto (fun k : ℝ => loss t k s) (𝓝[>] 0) (𝓝 (if s=0 then t else 0)) := by
  by_cases hz : s=0
  · subst s
    have hd : HasDerivAt (fun x : ℝ => 1-Real.exp (-t*x)) t 0 := by
      simpa [Pi.sub_def] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (((hasDerivAt_id (0:ℝ)).const_mul (-t)).exp)
    rw [if_pos rfl]
    have lim := hd.tendsto_slope_zero_right
    apply lim.congr' _
    filter_upwards [self_mem_nhdsWithin] with k hk
    change 0 < k at hk
    simp [loss,energy,Real.sqrt_sq hk.le,div_eq_inv_mul]
  · rw [if_neg hz]
    have hs : (0:ℝ)<s := by exact_mod_cast pos_iff_ne_zero.mpr hz
    have hd1 : HasDerivAt (fun k : ℝ => (s:ℝ)+k^2) 0 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).pow 2).const_add (s:ℝ)
    have hd2 : HasDerivAt (fun k => energy s k) 0 0 := by
      simpa [energy] using hd1.sqrt (by simpa using hs.ne')
    have hd : HasDerivAt (fun k => 1-Real.exp (-t*(energy s k-energy s 0))) 0 0 := by
      simpa [Pi.sub_def] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (((hd2.sub_const (energy s 0)).const_mul (-t)).exp)
    apply hd.tendsto_slope_zero_right.congr' _
    filter_upwards [self_mem_nhdsWithin] with k hk
    simp [loss,div_eq_inv_mul]

/-- The physical-time radial cusp measures exactly the atom at zero
in invariant mass. μ is the already time-damped finite mass measure. -/
theorem cusp (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℝ => ∫ s : ℝ≥0, loss t k s ∂μ) (𝓝[>] 0) (𝓝 (μ.real {0}*t)) := by
  let target : ℝ≥0 → ℝ := ({0} : Set ℝ≥0).indicator (fun _ => t)
  have limit : Tendsto (fun k : ℝ => ∫ s : ℝ≥0, loss t k s ∂μ) (𝓝[>] 0) (𝓝 (∫ s,target s ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => t)
    · exact Filter.Eventually.of_forall (fun k => by unfold loss energy; fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact ae_of_all _ fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (loss_bounds s.coe_nonneg hk ht).1]; exact (loss_bounds s.coe_nonneg hk ht).2
    · exact integrable_const _
    · apply ae_of_all
      intro s
      classical
      by_cases hz : s=0
      · subst s
        simpa [target] using loss_at t 0
      · simpa [target,Set.indicator_of_notMem (show s ∉ ({0}:Set ℝ≥0) from hz),hz] using loss_at t s
  simpa only [target,integral_indicator (measurableSet_singleton (0:ℝ≥0)),setIntegral_const,smul_eq_mul] using limit
end
end YangMillsMomentumBin
