import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2

/-! A fixed physical time step for the positive-energy spectral moments of a single hierarchy.
The approximating arrays must converge to its selected-phase moments. Neither that
identification nor a strict contraction for Wilson lattice data is assumed by the site. -/

namespace YangMillsInfrared

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

private theorem measurable_time : Measurable time :=
  (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable

private theorem posEnergy_meas : MeasurableSet {p : Spacetime | 0 < time p} :=
  measurableSet_lt measurable_const measurable_time

private theorem band_meas (m : ℝ) :
    MeasurableSet {p : Spacetime | 0 < time p ∧ time p < m} :=
  posEnergy_meas.inter (measurableSet_lt measurable_time measurable_const)

/-- Positive-energy Laplace moment at integer multiples of one physical time unit. -/
noncomputable def moment (μ : Measure Spacetime) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ p in {p : Spacetime | 0 < time p}, ENNReal.ofReal (Real.exp (-time p * n)) ∂μ

theorem moment_le_total (μ : Measure Spacetime) (n : ℕ) : moment μ n ≤ μ univ := by
  unfold moment
  calc
    _ ≤ ∫⁻ _ in {p : Spacetime | 0 < time p}, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) posEnergy_meas] with p hp
      apply (ENNReal.ofReal_le_one).mpr
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hp)) (Nat.cast_nonneg _)
    _ ≤ _ := by simpa using (measure_mono (μ := μ) (s := {p : Spacetime | 0 < time p}) (subset_univ _))

/-- A finite-time upper bound on the weight of an arbitrary low-energy window. -/
theorem weighted_band_le_moment (μ : Measure Spacetime) (a : ℝ) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-a * n)) * μ {p : Spacetime | 0 < time p ∧ time p < a}
      ≤ moment μ n := by
  let B := {p : Spacetime | 0 < time p ∧ time p < a}
  have hsub : B ⊆ {p : Spacetime | 0 < time p} := fun _ hp => hp.1
  calc
    _ = ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-a * n)) ∂μ := by simp [B]
    _ ≤ ∫⁻ p in B, ENNReal.ofReal (Real.exp (-time p * n)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) (band_meas a)] with p hp
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hp.2)) (Nat.cast_nonneg _)))
    _ ≤ _ := lintegral_mono_set hsub

/-- Fixed-time limits pass a one-step inequality even when the lattice contraction
factor varies with the cutoff and each fixed time has its own vanishing error. -/
theorem contraction_of_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    (A e : ι → ℕ → ℝ) (q : ι → ℝ) (D : ℕ → ℝ) (ρ : ℝ)
    (hA : ∀ n, Tendsto (fun i => A i n) l (𝓝 (D n)))
    (he : ∀ n, Tendsto (fun i => e i n) l (𝓝 0))
    (hq : Tendsto q l (𝓝 ρ))
    (hstep : ∀ n, ∀ᶠ i in l, A i (n+1) ≤ q i * A i n + e i n) :
    ∀ n, D (n+1) ≤ ρ * D n := by
  intro n
  simpa using le_of_tendsto_of_tendsto (hA (n+1)) ((hq.mul (hA n)).add (he n)) (hstep n)

theorem iterate_contraction (D : ℕ → ℝ) {m : ℝ}
    (step : ∀ n, D (n+1) ≤ Real.exp (-m) * D n) (n : ℕ) :
    D n ≤ Real.exp (-m * n) * D 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ Real.exp (-m) * D n := step n
      _ ≤ Real.exp (-m) * (Real.exp (-m * n) * D 0) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- The positive-energy diagonal measure has no mass below m under the one-step estimate. -/
theorem band_null_of_contraction (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ)
    (step : ∀ n, (moment μ (n+1)).toReal ≤ Real.exp (-m) * (moment μ n).toReal) :
    μ {p : Spacetime | 0 < time p ∧ time p < m} = 0 := by
  have hfin (n : ℕ) : moment μ n ≠ ⊤ :=
    ((moment_le_total μ n).trans_lt (measure_lt_top μ univ)).ne
  apply OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.band_null_of_moment_bound
  refine ⟨(moment μ 0).toNNReal, Filter.Eventually.frequently (Filter.Eventually.of_forall ?_)⟩
  intro n
  have hb := iterate_contraction (fun k => (moment μ k).toReal) step n
  have hs : Real.exp (m * n) * (moment μ n).toReal ≤ (moment μ 0).toReal := by
    calc
      _ ≤ Real.exp (m * n) * (Real.exp (-m * n) * (moment μ 0).toReal) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp
  have scaled : (∫⁻ p in {p : Spacetime | 0 < time p},
      ENNReal.ofReal (Real.exp ((m - time p) * n)) ∂μ) =
      ENNReal.ofReal (Real.exp (m * n)) * moment μ n := by
    unfold moment
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro p
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  rw [scaled, ENNReal.coe_toNNReal (hfin 0), ← ENNReal.ofReal_toReal (hfin n),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (ENNReal.ofReal_le_ofReal hs).trans_eq (ENNReal.ofReal_toReal (hfin 0))

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- If all cyclic words of this same hierarchy satisfy the block inequality at
one common rate, the full spectral projection on the open band vanishes. -/
theorem projection_zero_of_contraction (T : Hierarchy C) (R : T.Reconstructed) (m : ℝ)
    (step : ∀ (w : List (T.labels.carrier × YangMills.TestFunction)) (n : ℕ),
      let μ := T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1
      (moment μ (n+1)).toReal ≤ Real.exp (-m) * (moment μ n).toReal) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  let E := T.theory.energyMomentum
  let B := {p : Spacetime | 0 < time p ∧ time p < m}
  let P := E.projection B
  have hker : T.theory.fields.domain ≤ P.ker := by
    rw [R.wightman.w1.domain.cyclicVacuum, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    let v := (T.theory.fields.vector w).1
    have hn : E.diagonal v B = 0 := band_null_of_contraction _ m (step w)
    have idemp : P (P v) = P v := by
      have hi := E.intersection (band_meas m) (band_meas m)
      rw [inter_self] at hi
      exact DFunLike.congr_fun hi v
    have innerEq := P.adjoint_inner_left (P v) v
    rw [show P.adjoint = P from E.selfAdjoint (band_meas m), idemp,
      ← E.diagonalIdentity (band_meas m)] at innerEq
    change P v = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change inner ℂ (P v) (P v) = ((E.diagonal v).real B : ℂ) at innerEq
    rw [Measure.real, hn] at innerEq
    exact innerEq.trans (by simp)
  apply ContinuousLinearMap.ext
  intro v
  exact closure_minimal (show (T.theory.fields.domain : Set T.H.carrier) ⊆ P.ker from hker)
    P.isClosed_ker (R.wightman.w1.domain.denseDomain v)


/-- An empty band forces the one-time-step ratio for every vector and every n. -/
theorem contraction_of_band_null (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ)
    (hz : μ {p : Spacetime | 0 < time p ∧ time p < m} = 0) (n : ℕ) :
    (moment μ (n+1)).toReal ≤ Real.exp (-m) * (moment μ n).toReal := by
  let A := {p : Spacetime | 0 < time p}
  have hem : (μ.restrict A) {p | time p < m} = 0 := by
    rw [Measure.restrict_apply (measurableSet_lt measurable_time measurable_const)]
    simpa only [A, Set.inter_comm, Set.ofPred_and] using hz
  have hae : ∀ᵐ p ∂μ.restrict A, m ≤ time p := by simpa [ae_iff, not_le] using hem
  have hb : moment μ (n+1) ≤ ENNReal.ofReal (Real.exp (-m)) * moment μ n := by
    unfold moment
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hae] with p hp
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hfin : moment μ n ≠ ⊤ :=
    ((moment_le_total μ n).trans_lt (measure_lt_top μ univ)).ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

/-- At the original PVM the fixed-time recurrence on cyclic words exactly
detects the open band. A violation at a single word and time rules out this m. -/
theorem band_iff_word_contractions (T : Hierarchy C) (R : T.Reconstructed) (m : ℝ) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
    ∀ (w : List (T.labels.carrier × YangMills.TestFunction)) (n : ℕ),
      let μ := T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1
      (moment μ (n+1)).toReal ≤ Real.exp (-m) * (moment μ n).toReal := by
  constructor
  · intro hz w n
    apply contraction_of_band_null
    let v := (T.theory.fields.vector w).1
    have h := T.theory.energyMomentum.diagonalIdentity (band_meas m) v
    rw [hz] at h
    have hr : (T.theory.energyMomentum.diagonal v).real {p | 0 < time p ∧ time p < m} = 0 := by
      exact_mod_cast (by simpa using h : (((T.theory.energyMomentum.diagonal v).real
        {p | 0 < time p ∧ time p < m} : ℝ) : ℂ) = 0)
    exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)
  · exact projection_zero_of_contraction T R m


/-- Apply the lattice-to-continuum passage and the spectral criterion to the
same selected hierarchy. The rate is shared by all words, and the errors need
only vanish at each fixed physical time and word. -/
theorem band_of_approximate_blocks {ι : Type*} {l : Filter ι} [l.NeBot]
    (T : Hierarchy C) (R : T.Reconstructed) {ρ : ℝ} (hpos : 0 < ρ) (hstrict : ρ < 1)
    (q : ι → ℝ) (hq : Tendsto q l (𝓝 ρ))
    (approximation : ∀ w : List (T.labels.carrier × YangMills.TestFunction),
      let μ := T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1
      ∃ A e : ι → ℕ → ℝ,
        (∀ n, Tendsto (fun i => A i n) l (𝓝 (moment μ n).toReal)) ∧
        (∀ n, Tendsto (fun i => e i n) l (𝓝 0)) ∧
        ∀ n, ∀ᶠ i in l, A i (n+1) ≤ q i * A i n + e i n) :
    0 < -Real.log ρ ∧ T.theory.energyMomentum.projection
      {p | 0 < time p ∧ time p < -Real.log ρ} = 0 := by
  refine ⟨neg_pos.mpr (Real.log_neg hpos hstrict), ?_⟩
  apply projection_zero_of_contraction T R
  intro w
  obtain ⟨A,e,hA,he,hstep⟩ := approximation w
  simpa only [neg_neg, Real.exp_log hpos] using
    contraction_of_limits A e q _ ρ hA he hq hstep

/-- The running-coupling requirement excludes every fixed bounded-beta regime,
uniformly in all physical volumes along the mesh limit. -/
theorem beta_eventually_exceeds (W : WilsonRegularity C) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ p, B < C.beta N p := by
  obtain ⟨s, hs, hrun⟩ := W.running
  have hden : Tendsto (fun N : ℕ => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hlog : Tendsto (fun N => Real.log (C.mesh N)⁻¹) atTop atTop := by
    simpa [WilsonFamily.mesh, Function.comp_def] using Real.tendsto_log_atTop.comp hden
  have hs2 : 0 < s/2 := by positivity
  filter_upwards [hrun (s/2) hs2, hlog.eventually_gt_atTop (max 0 (B/(s/2)))] with N hN hL
  intro p
  have hp : 0 < Real.log (C.mesh N)⁻¹ := (le_max_left ..).trans_lt hL
  have hratio := (abs_lt.mp (hN p)).1
  have hlo : s/2 < C.beta N p / Real.log (C.mesh N)⁻¹ := by linarith
  have hB := (div_lt_iff₀ hs2).mp ((le_max_right ..).trans_lt hL)
  exact hB.trans ((mul_comm _ _).trans_lt ((lt_div_iff₀ hp).mp hlo))

end YangMillsInfrared
