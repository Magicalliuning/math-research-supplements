import GridScale

/-! A single sequence of finite sums computes every continuous test
integral. In particular it works for both signs of each coordinate. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric SimplexCone
open scoped ENNReal Pointwise
namespace Wang.Grid

variable {d : ℕ} {K : Set (Vec d)} {g : Vec d → ℝ}

def quad (hk : Body K) (m : ℕ) (g : Vec d → ℝ) :=
  weight d m * ∑ a ∈ outer hk m, g (pos m a)

theorem quadrature (hk : Body K) (hg : Continuous g) :
    Tendsto (fun m => quad hk m g) atTop (𝓝 (∫ x in K, g x)) := by
  let G (m : ℕ) (x : Vec d) := g (pos m (cell m x))
  let F (m : ℕ) := (region m (outer hk m)).indicator (G m)
  have hc : IsCompact (patch K) := hk.1.cthickening
  obtain ⟨C,hC⟩ := hc.bddAbove_image hg.norm.continuousOn
  let b := (patch K).indicator (fun _ => max C 0)
  have hb : Integrable b := (integrableOn_const (C := max C 0) hc.measure_lt_top.ne).integrable_indicator
    hc.measurableSet
  have hm (m : ℕ) : AEStronglyMeasurable (F m) volume := by
    have hx : Measurable (G m) := (measurable_of_countable (fun a => g (pos m a))).comp (cell_meas m)
    exact hx.aestronglyMeasurable.indicator (region_meas _ _)
  have hh (m : ℕ) : ∀ᵐ x ∂volume, ‖F m x‖ ≤ b x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ region m (outer hk m)
    · unfold F b
      rw [indicator_of_mem hx,indicator_of_mem (region_patch hk m hx)]
      exact (hC (mem_image_of_mem _ (outer_patch hk m (a := cell m x) hx))).trans (le_max_left _ _)
    unfold F
    rw [indicator_of_notMem hx,norm_zero]
    exact indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hl : ∀ᵐ x ∂volume, Tendsto (fun m => F m x) atTop (𝓝 (K.indicator g x)) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      apply ((hg.tendsto x).comp (pos_limit x)).congr'
      filter_upwards [region_stable hk x] with m hm
      unfold F
      rw [indicator_of_mem (hm.mpr hx)]
      rfl
    rw [indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [region_stable hk x] with m hm
    unfold F
    rw [indicator_of_notMem (hm.not.mpr hx)]
  have he (m : ℕ) : (∫ x, F m x) = quad hk m g := by
    unfold F
    rw [integral_indicator (region_meas _ _)]
    exact region_sum _ _ (fun a => g (pos m a))
  simpa only [integral_indicator hk.1.measurableSet,he] using
    tendsto_integral_of_dominated_convergence b hm hb hh hl

theorem mass_limit (hk : Body K) :
    Tendsto (fun m => weight d m * (outer hk m).card) atTop (𝓝 (volume.real K)) := by
  simpa only [quad,setIntegral_const,smul_eq_mul,Finset.sum_const,nsmul_eq_mul,mul_one]
    using quadrature hk (continuous_const (y := (1:ℝ)))

lemma outer_limit (hk : Body K) {x : ℕ → Vec d} {y : Vec d} {φ : ℕ → ℕ}
    (hx : ∀ m, ∃ a ∈ outer hk (φ m), x m = pos (φ m) a)
    (hφ : Tendsto φ atTop atTop) (hy : Tendsto x atTop (𝓝 y)) : y ∈ K := by
  have he := ((continuous_infDist_pt K).tendsto y).comp hy
  have ht := (inv_zero.comp hφ).mul_const (d+3:ℝ)
  rw [zero_mul] at ht
  have hl : infDist y K ≤ 0 := by
    apply le_of_tendsto_of_tendsto he ht
    apply Eventually.of_forall
    intro m
    obtain ⟨a,ha,h⟩ := hx m
    obtain ⟨z,hz,hz'⟩ := outer_close hk _ ha
    change infDist (x m) K ≤ _
    rw [h]
    exact (infDist_le_dist_of_mem hz).trans hz'
  have hu := (mem_closure_iff_infDist_zero (hk.2.2.mono interior_subset)).mpr
    (hl.antisymm infDist_nonneg)
  rwa [hk.1.isClosed.closure_eq] at hu

def bound (R : ℤ) (m : ℕ) : ℤ := ((m:ℤ)+1)*R

lemma bound_cast (R : ℤ) (m : ℕ) : (bound R m : ℝ) = scale m * R := by
  simp [bound,scale]

theorem box (hk : Body K) : ∃ R : ℤ, ∀ m, ∀ a ∈ outer hk m, ∀ j, |a j| ≤ bound R m := by
  have hc : IsCompact (patch K) := hk.1.cthickening
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨R,hR⟩ := exists_int_gt r
  refine ⟨R,fun m a ha j => ?_⟩
  have hh := (norm_le_pi_norm _ j).trans
    ((mem_closedBall_zero_iff.mp (hr (outer_patch hk m ha))).trans hR.le)
  change ‖(scale m)⁻¹ * (a j:ℝ)‖ ≤ (R:ℝ) at hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (scale_pos m)),
    inv_mul_le_iff₀ (scale_pos m),← bound_cast] at hh
  exact_mod_cast hh

end Wang.Grid
