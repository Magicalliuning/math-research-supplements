import YangMillsMomentumCovariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace YangMillsTraceEnergy
open MeasureTheory Filter Set
open scoped Topology
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
noncomputable section

def window {X : Type*} (u : X → ℝ) (b : ℝ) := {p | 0<u p ∧ u p≤b}

theorem measurable_window {X : Type*} [MeasurableSpace X] {u : X → ℝ} (hu : Measurable u) (b : ℝ) :
    MeasurableSet (window u b) :=
  (measurableSet_lt measurable_const hu).inter (measurableSet_le hu measurable_const)

/-- A finite negative moment on the punctured positive interval gives
little-o for its spectral mass, including at an eigenvalue at the right endpoint. -/
theorem moment_window {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : X → ℝ)
    (hu : Measurable u) (k : ℕ)
    (hi : Integrable ((window u 1).indicator (fun x => ((u x)^k)⁻¹)) μ) :
    Tendsto (fun b : ℝ => μ.real (window u b)/b^k) (𝓝[>] 0) (𝓝 0) := by
  let F (b : ℝ) := (window u b).indicator (fun _ : X => (b^k)⁻¹)
  let W := (window u 1).indicator (fun x => ((u x)^k)⁻¹)
  have me (b : ℝ) : AEStronglyMeasurable (F b) μ :=
    (measurable_const.indicator (measurable_window hu b)).aestronglyMeasurable
  have leone : ∀ᶠ b : ℝ in 𝓝[>] 0, b<1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  have dom : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ᵐ p ∂μ, ‖F b p‖ ≤ W p := by
    filter_upwards [leone] with b hb
    apply ae_of_all
    intro p
    by_cases h : p ∈ window u b
    · have pos := h.1
      have h1 : p ∈ window u 1 := ⟨pos,h.2.trans hb.le⟩
      rw [show F b p=(b^k)⁻¹ from Set.indicator_of_mem h _,show W p=((u p)^k)⁻¹ from Set.indicator_of_mem h1 _]
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (pos.le.trans h.2) k))]
      exact inv_anti₀ (pow_pos pos k) (pow_le_pow_left₀ pos.le h.2 k)
    · rw [show F b p=0 from Set.indicator_of_notMem h _,norm_zero]
      by_cases h1 : p ∈ window u 1
      · rw [show W p=((u p)^k)⁻¹ from Set.indicator_of_mem h1 _]
        exact inv_nonneg.mpr (pow_nonneg h1.1.le k)
      · rw [show W p=0 from Set.indicator_of_notMem h1 _]
  have lim (p : X) : Tendsto (fun b => F b p) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases h : 0 < u p
    · have small : ∀ᶠ b : ℝ in 𝓝[>] 0, b < u p := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)
      filter_upwards [small] with b hb
      exact (Set.indicator_of_notMem (fun (hh : p ∈ window u b) => hb.not_ge hh.2) _).symm
    · exact Filter.Eventually.of_forall fun b =>
        (Set.indicator_of_notMem (fun (hh : p ∈ window u b) => h hh.1) _).symm
  have tend := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F)
    (f := fun _ : X => (0:ℝ)) W (Filter.Eventually.of_forall me) dom hi (ae_of_all _ lim)
  simpa only [F,integral_indicator (measurable_window hu _),setIntegral_const,
    smul_eq_mul,← div_eq_mul_inv,integral_zero] using tend

theorem projection_norm {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    (v : H.carrier) {s : Set Spacetime} (hs : MeasurableSet s) :
    ‖E.projection s v‖^2=(E.diagonal v).real s := by
  have idem := DFunLike.congr_fun (E.intersection hs hs) v
  change E.projection s (E.projection s v)=E.projection (s ∩ s) v at idem
  rw [Set.inter_self] at idem
  have h := (E.projection s).adjoint_inner_left (E.projection s v) v
  rw [E.selfAdjoint hs,idem,← E.diagonalIdentity hs] at h
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

theorem trace_window {H : HilbertSpace} (E : EnergyMomentumMeasure H) (v : H.carrier)
    (hi : Integrable ((window time 1).indicator (fun p => ((time p)^6)⁻¹)) (E.diagonal v)) :
    Tendsto (fun b : ℝ => ‖E.projection (window time b) v‖^2/b^6) (𝓝[>] 0) (𝓝 0) := by
  have mt : Measurable time := (PiLp.continuous_apply 2 _ timeAxis).measurable
  simp_rw [projection_norm E v (measurable_window mt _)]
  exact moment_window (E.diagonal v) time mt 6 hi
/-- A nonzero soft coefficient of a single genuine vector rules out every
open gap for this very PVM. The coefficient is a hypothesis: in the
stress application it is proportional to the longitudinal null atom. -/
theorem nonempty_of_soft_coefficient {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    (v : H.carrier) (k : ℕ) {a : ℝ} (ha : a ≠ 0)
    (lim : Tendsto (fun b : ℝ => ‖E.projection (window time b) v‖^2/b^k)
      (𝓝[>] 0) (𝓝 a)) (m : ℝ) (hm : 0 < m) :
    E.projection {p | 0 < time p ∧ time p < m} ≠ 0 := by
  intro empty
  have mt : Measurable time := (PiLp.continuous_apply 2 _ timeAxis).measurable
  let B : Set Spacetime := {p | 0 < time p ∧ time p < m}
  have mb : MeasurableSet B := (measurableSet_lt measurable_const mt).inter
    (measurableSet_lt mt measurable_const)
  have near : ∀ᶠ b : ℝ in 𝓝[>] 0, b < m := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm)
  have zeroLim : Tendsto (fun b : ℝ => ‖E.projection (window time b) v‖^2/b^k)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [near] with b hb
    have sub : window time b ⊆ B := fun _ h => ⟨h.1,h.2.trans_lt hb⟩
    have prod := E.intersection mb (measurable_window mt b)
    rw [inter_eq_right.mpr sub] at prod
    change E.projection B = 0 at empty
    rw [empty] at prod
    rw [← prod]
    simp
  exact ha (tendsto_nhds_unique lim zeroLim)

end
end YangMillsTraceEnergy
