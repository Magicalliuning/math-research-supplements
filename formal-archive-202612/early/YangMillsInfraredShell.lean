import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-! An infrared criterion for the original energy–momentum PVM. Constants in a
quadratic shell bound may depend on the vector if the bound holds on the entire
Hilbert space. A bound merely on a dense set requires additional uniformity. -/

namespace YangMillsInfraredShell
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology

def band (u : ℝ) : Set Spacetime := {p | 0 < time p ∧ time p < u}

private theorem band_meas (u : ℝ) : MeasurableSet (band u) := by
  have ht : Measurable time :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable
  exact (measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const)

variable {H : HilbertSpace} (E : EnergyMomentumMeasure H)

private theorem idem (u : ℝ) (v : H.carrier) :
    E.projection (band u) (E.projection (band u) v) = E.projection (band u) v := by
  have hi := E.intersection (band_meas u) (band_meas u)
  rw [inter_self] at hi
  exact DFunLike.congr_fun hi v

theorem shell_mass (u : ℝ) (v : H.carrier) :
    (E.diagonal v).real (band u) = ‖E.projection (band u) v‖ ^ 2 := by
  have h := (E.projection (band u)).adjoint_inner_left (E.projection (band u) v) v
  rw [E.selfAdjoint (band_meas u), idem, ← E.diagonalIdentity (band_meas u)] at h
  calc
    _ = (inner ℂ (E.projection (band u) v) (E.projection (band u) v)).re :=
      (congrArg Complex.re h).symm
    _ = _ := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- A shell estimate uniform relative to the Hilbert norm on any dense set
suffices at just one scale. The set may, for example, be the linear field domain. -/
theorem zero_of_dense_shell_bound {S : Set H.carrier} (hd : Dense S)
    {u c : ℝ} (hc : c < 1)
    (h : ∀ v ∈ S, (E.diagonal v).real (band u) ≤ c * ‖v‖^2) :
    E.projection (band u) = 0 := by
  let P := E.projection (band u)
  have hall : ∀ v, ‖P v‖^2 ≤ c * ‖v‖^2 := by
    intro v
    change v ∈ {x : H.carrier | ‖P x‖^2 ≤ c * ‖x‖^2}
    apply closure_minimal (t := {x | ‖P x‖^2 ≤ c * ‖x‖^2}) ?_ ?_ (hd v)
    · intro x hx
      change ‖E.projection (band u) x‖^2 ≤ c * ‖x‖^2
      rw [← shell_mass]
      exact h x hx
    · exact isClosed_le (P.continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  apply ContinuousLinearMap.ext
  intro v
  change P v = 0
  by_contra hne
  have hpos : 0 < ‖P v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hp := hall (P v)
  rw [show P (P v) = P v from idem E u v] at hp
  nlinarith [mul_pos (sub_pos.mpr hc) hpos]


/-- If a low-energy band is occupied, normalized shell bounds on every dense
test set must approach the full projection weight, even at that single scale. -/
theorem witness_of_occupied_band {S : Set H.carrier} (hd : Dense S) {u c : ℝ}
    (hne : E.projection (band u) ≠ 0) (hc : c < 1) :
    ∃ v ∈ S, c * ‖v‖^2 < (E.diagonal v).real (band u) := by
  by_contra! h
  exact hne (zero_of_dense_shell_bound E hd hc h)

/-- Pointwise quadratic shell bounds on the complete Hilbert space give an
open empty band by uniform boundedness applied to rescaled spectral projections. -/
theorem gap_of_pointwise_shells
    (shells : ∀ v : H.carrier, ∃ C : ℝ, ∀ u ∈ Ioc (0:ℝ) 1,
      (E.diagonal v).real (band u) ≤ C * u^2) :
    ∃ m : ℝ, 0 < m ∧ E.projection (band m) = 0 := by
  let d (n : ℕ) : ℝ := (n : ℝ) + 1
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  let P (n : ℕ) := E.projection (band (d n)⁻¹)
  let A (n : ℕ) := (d n) • P n
  have hbound (v : H.carrier) : ∃ C' : ℝ, ∀ n, ‖A n v‖ ≤ C' := by
    obtain ⟨C, hC⟩ := shells v
    refine ⟨Real.sqrt C, fun n => ?_⟩
    have hu : (d n)⁻¹ ∈ Ioc (0:ℝ) 1 := by
      refine ⟨inv_pos.mpr (hd n), ?_⟩
      exact inv_le_one_of_one_le₀ (by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hs := hC _ hu
    rw [shell_mass, inv_pow, ← div_eq_mul_inv] at hs
    have ht := (le_div_iff₀ (sq_pos_of_pos (hd n))).mp hs
    change ‖(d n) • (P n v)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hd n).le]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, mul_comm]
    exact ht
  obtain ⟨B,hB⟩ := banach_steinhaus hbound
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hlt : B < d n := by dsimp [d]; linarith
  refine ⟨(d n)⁻¹, inv_pos.mpr (hd n), ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change P n v = 0
  by_contra hne
  have hp := (A n).le_opNorm (P n v)
  change ‖d n • P n (P n v)‖ ≤ _ at hp
  rw [show P n (P n v) = P n v from idem E _ v, norm_smul, Real.norm_of_nonneg (hd n).le] at hp
  have hb := (le_of_mul_le_mul_right hp (norm_pos_iff.mpr hne)).trans (hB n)
  exact (not_le.mpr hlt) hb

/-- Exact characterization on each individual hierarchy, with constants allowed
to vary with the Hilbert vector. -/
theorem gap_iff_pointwise_shells {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) :
    (∃ m : ℝ, 0 < m ∧ T.theory.energyMomentum.projection (band m) = 0) ↔
    ∀ v : T.H.carrier, ∃ K : ℝ, ∀ u ∈ Ioc (0:ℝ) 1,
      (T.theory.energyMomentum.diagonal v).real (band u) ≤ K * u^2 := by
  let E := T.theory.energyMomentum
  constructor
  · rintro ⟨m,hm,hz⟩ v
    let μ := E.diagonal v
    refine ⟨μ.real univ / m^2, fun u hu => ?_⟩
    change μ.real (band u) ≤ μ.real univ / m^2 * u^2
    by_cases hum : u ≤ m
    · have hsub : band u ⊆ band m := fun p hp => ⟨hp.1, hp.2.trans_le hum⟩
      have hz' : μ.real (band m) = 0 := by
        change (T.theory.energyMomentum.diagonal v).real (band m) = 0
        rw [shell_mass, hz]; simp
      have hmono := measureReal_mono (μ := μ) hsub
      rw [hz'] at hmono
      exact hmono.trans (by positivity)
    · have hmul : m^2 ≤ u^2 := by nlinarith [sq_nonneg (u-m), mul_nonneg hm.le (sub_nonneg.mpr (le_of_not_ge hum))]
      calc
        _ ≤ μ.real univ := measureReal_mono (subset_univ _)
        _ = μ.real univ / m^2 * m^2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
  · exact gap_of_pointwise_shells E

/-- Unconditionally, the low-energy weights tend to zero on every Hilbert vector.
This asserts pointwise convergence with no rate. -/
theorem shrinking_band_tendsto_zero (v : H.carrier) :
    Tendsto (fun n : ℕ => E.diagonal v (band (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  let s (n : ℕ) := band (1 / ((n : ℝ) + 1))
  have hmono : Antitone s := by
    intro n k hnk p hp
    refine ⟨hp.1, hp.2.trans_le ?_⟩
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add (Nat.cast_le.mpr hnk) le_rfl
  have hempty : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hall := Set.mem_iInter.mp hp
    have hpos : 0 < time p := (hall 0).1
    have hsmall := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hpos)
    obtain ⟨n, hn⟩ := hsmall.exists
    exact (not_lt.mpr hn.le) (hall n).2
  simpa only [hempty, measure_empty, Function.comp_def, s] using
    (tendsto_measure_iInter_atTop (μ := E.diagonal v)
      (fun n => (band_meas _).nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩)

end YangMillsInfraredShell
