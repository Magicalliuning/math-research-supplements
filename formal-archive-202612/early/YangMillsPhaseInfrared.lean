import YangMillsInfrared

/-! Descent of an infrared estimate from a full-support phase mixture to each
specified phase. The exponential estimate on the mixture is a hypothesis. -/
namespace YangMillsPhaseInfrared
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

/-- A positive discrete slope of a nonnegative convex sequence forces linear growth. -/
private theorem slope_le_future (a : ℕ → ℝ) (h0 : ∀ n, 0 ≤ a n)
    (hc : ∀ n, a (n+1)-a n ≤ a (n+2)-a (n+1)) (n k : ℕ) :
    (k : ℝ) * max (a (n+1) - a n) 0 ≤ a (n+k) := by
  have hmono := monotone_nat_of_le_succ hc
  by_cases hp : 0 ≤ a (n+1)-a n
  · rw [max_eq_left hp]
    induction k with
    | zero => simpa using h0 n
    | succ k ih =>
      have hstep : a (n+1)-a n ≤ a (n+k+1)-a (n+k) := hmono (Nat.le_add_right n k)
      push_cast
      change ((k:ℝ)+1) * _ ≤ a (n+k+1)
      linarith
  · simpa [max_eq_right (le_of_not_ge hp)] using h0 (n+k)

/-- Sparse bounds on means of convex profiles imply pointwise monotonicity, even
at a character of measure zero. Only the phase measure needs full support. -/
theorem antitone_of_bounded_mean {I : Type*} [TopologicalSpace I] [CompactSpace I]
    [MeasurableSpace I] [BorelSpace I] (π : Measure I) [IsFiniteMeasure π] [π.IsOpenPosMeasure]
    (a : ℕ → I → ℝ) (hc : ∀ n, Continuous (a n)) (hn : ∀ n i, 0 ≤ a n i)
    (hconv : ∀ n i, a (n+1) i - a n i ≤ a (n+2) i - a (n+1) i)
    (havg : ∃ C : ℝ, ∃ᶠ k : ℕ in atTop, (∫ i, a k i ∂π) ≤ C) :
    ∀ i, Antitone (fun n => a n i) := by
  obtain ⟨C,hC⟩ := havg
  intro i
  apply antitone_nat_of_succ_le
  intro n
  let f (j : I) := max (a (n+1) j - a n j) 0
  have cf : Continuous f := ((hc _).sub (hc _)).max continuous_const
  have nf (j : I) : 0 ≤ f j := le_max_right ..
  have z : ∫ j, f j ∂π = 0 := by
    by_contra hz
    have pos := lt_of_le_of_ne (integral_nonneg nf) (Ne.symm hz)
    obtain ⟨K,hK⟩ := exists_nat_gt (C / ∫ j, f j ∂π)
    obtain ⟨t,ht,havg⟩ := frequently_atTop.mp hC (n+K)
    have hf : (K:ℝ) * (∫ j, f j ∂π) ≤ ∫ j, a t j ∂π := by
      rw [← integral_const_mul]
      apply integral_mono ((cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
        ((hc _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro j
      have hk : K ≤ t-n := by omega
      have h := slope_le_future (fun k => a k j) (fun k => hn k j) (fun k => hconv k j) n (t-n)
      rw [show n+(t-n)=t by omega] at h
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (nf j)).trans h
    exact (not_lt_of_ge (hf.trans havg)) ((div_lt_iff₀ pos).mp hK)
  have ha := (integral_eq_zero_iff_of_nonneg nf
    (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp z
  have hfe : f = fun _ => 0 := Measure.eq_of_ae_eq ha cf continuous_const
  have hh : a (n+1) i - a n i ≤ 0 := (le_max_left _ _).trans_eq (congrFun hfe i)
  linarith

/-- A unit physical-time multiplier. Negative energies are clamped for the
definition on all spacetime; on the forward cone this is exp(-E). -/
def multiplier (p : Spacetime) : ℝ := Real.exp (-max 0 (time p))

private theorem multiplier_cont : Continuous multiplier := Real.continuous_exp.comp
  (continuous_const.max (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis)).neg

private theorem multiplier_bounds (p : Spacetime) : 0 < multiplier p ∧ multiplier p ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left ..))⟩

def heat (μ : Measure Spacetime) (n : ℕ) : ℝ := ∫ p, multiplier p ^ n ∂μ

private theorem integrable_power (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun p => multiplier p ^ n) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' (multiplier_cont.pow n).aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    change ‖multiplier p ^ n‖ ≤ 1
    rw [Real.norm_of_nonneg (pow_nonneg (multiplier_bounds p).1.le _)]
    exact pow_le_one₀ (multiplier_bounds p).1.le (multiplier_bounds p).2

/-- Exponential scaling of a first physical-time difference removes all
zero-energy atoms without knowing their weights in the individual phases. -/
def profile (μ : Measure Spacetime) (m : ℝ) (n : ℕ) :=
  (Real.exp m)^n * (heat μ n - heat μ (n+1))

private def weight (m : ℝ) (n : ℕ) (p : Spacetime) :=
  (Real.exp m * multiplier p)^n * (1-multiplier p)

private theorem weight_nonneg (m : ℝ) (n : ℕ) (p : Spacetime) : 0 ≤ weight m n p :=
  mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (multiplier_bounds p).1.le) _) (sub_nonneg.mpr (multiplier_bounds p).2)

private theorem weight_cont (m : ℝ) (n : ℕ) : Continuous (weight m n) :=
  ((continuous_const.mul multiplier_cont).pow n).mul (continuous_const.sub multiplier_cont)

private theorem weight_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ) (n : ℕ) :
    Integrable (weight m n) μ := by
  apply (integrable_const (μ := μ) ((Real.exp m)^n)).mono' (weight_cont m n).aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  rw [Real.norm_of_nonneg (weight_nonneg ..)]
  unfold weight
  apply (mul_le_of_le_one_right (pow_nonneg (mul_nonneg (Real.exp_pos _).le (multiplier_bounds p).1.le) _)
    (by linarith [(multiplier_bounds p).1])).trans
  exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (multiplier_bounds p).1.le)
    (mul_le_of_le_one_right (Real.exp_pos _).le (multiplier_bounds p).2) _

theorem profile_integral (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ) (n : ℕ) :
    profile μ m n = ∫ p, weight m n p ∂μ := by
  unfold profile heat
  rw [← integral_sub (integrable_power μ _) (integrable_power μ _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [weight, mul_pow, pow_succ]
  ring

theorem profile_nonneg (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ) (n : ℕ) :
    0 ≤ profile μ m n := by
  rw [profile_integral]
  exact integral_nonneg (weight_nonneg m n)

theorem profile_convex (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ) (n : ℕ) :
    profile μ m (n+1) - profile μ m n ≤ profile μ m (n+2) - profile μ m (n+1) := by
  simp_rw [profile_integral]
  rw [← integral_sub (weight_integrable ..) (weight_integrable ..),
    ← integral_sub (weight_integrable ..) (weight_integrable ..)]
  apply integral_mono ((weight_integrable ..).sub (weight_integrable ..))
    ((weight_integrable ..).sub (weight_integrable ..))
  intro p
  have h := mul_nonneg (weight_nonneg m n p) (sq_nonneg (Real.exp m * multiplier p - 1))
  change weight m (n+1) p - weight m n p ≤ weight m (n+2) p - weight m (n+1) p
  unfold weight at *
  simp only [pow_succ, pow_zero, one_mul] at *
  nlinarith only [h]

theorem band_null_of_bounded_profile (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ)
    (h : ∃ C : ℝ, ∀ n, profile μ m n ≤ C) : μ {p | 0 < time p ∧ time p < m} = 0 := by
  obtain ⟨C,hC⟩ := h
  let f (n : ℕ) (p : Spacetime) := ENNReal.ofReal (weight m n p)
  have hm (n : ℕ) : Measurable (f n) := ENNReal.measurable_ofReal.comp (weight_cont m n).measurable
  have hb (n : ℕ) : (∫⁻ p, f n p ∂μ) ≤ ENNReal.ofReal C := by
    change (∫⁻ p, ENNReal.ofReal (weight m n p) ∂μ) ≤ ENNReal.ofReal C
    rw [← ofReal_integral_eq_lintegral_ofReal (weight_integrable μ m n)
      (Eventually.of_forall (weight_nonneg m n)), ← profile_integral]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hfin : (∫⁻ p, liminf (fun n => f n p) atTop ∂μ) < ⊤ :=
    (lintegral_liminf_le hm).trans_lt ((liminf_le_of_frequently_le'
      (Frequently.of_forall hb)).trans_lt ENNReal.ofReal_lt_top)
  have hh : ∀ᵐ p ∂μ, ¬ (0 < time p ∧ time p < m) := by
    filter_upwards [ae_lt_top (Measurable.liminf hm) hfin.ne] with p hp
    rintro ⟨he,hem⟩
    have heq : multiplier p = Real.exp (-time p) := by simp [multiplier, max_eq_right he.le]
    have hbase : 1 < Real.exp m * multiplier p := by
      rw [heq, ← Real.exp_add, Real.one_lt_exp_iff]; linarith
    have hfac : 0 < 1-multiplier p := by rw [heq]; exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have ht : Tendsto (fun n : ℕ => weight m n p) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hbase).atTop_mul_const hfac
    have he' : Tendsto (fun n => f n p) atTop (𝓝 ⊤) := ENNReal.tendsto_ofReal_atTop.comp ht
    rw [he'.liminf_eq] at hp
    exact lt_irrefl _ hp
  simpa [ae_iff] using hh

/-- One time difference gains one inverse power of time on a positive
spectral measure; the zero-energy atom cancels. -/
private theorem scalar_damping (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    ((n:ℝ)+1) * x^n * (1-x) ≤ 1 := by
  have h (k : ℕ) : ((k:ℝ)+1) * x^k * (1-x) ≤ 1 - x^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ha := mul_le_mul_of_nonneg_left ih h0
      have hb := mul_le_of_le_one_left (sub_nonneg.mpr h1) (show x^(k+1) ≤ 1 from pow_le_one₀ h0 h1)
      push_cast
      simp only [pow_succ] at ha hb ⊢
      nlinarith only [ha,hb]
  exact (h n).trans (sub_le_self _ (pow_nonneg h0 _))

def positiveHeat (μ : Measure Spacetime) (n : ℕ) : ℝ :=
  ∫ p in {p : Spacetime | 0 < time p}, multiplier p ^ n ∂μ

theorem difference_le_positive_heat (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (n t : ℕ) (ht : 2*n ≤ t) :
    ((n:ℝ)+1) * (heat μ t - heat μ (t+1)) ≤ positiveHeat μ n := by
  let A := {p : Spacetime | 0 < time p}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable
  have hread : heat μ t - heat μ (t+1) = ∫ p, weight 0 t p ∂μ := by
    simpa [profile] using profile_integral μ 0 t
  rw [hread, ← integral_const_mul, positiveHeat, ← integral_indicator hA]
  apply integral_mono ((weight_integrable μ 0 t).const_mul _) ((integrable_power μ n).indicator hA)
  intro p
  by_cases hp : p ∈ A
  · rw [Set.indicator_of_mem hp]
    have hx := multiplier_bounds p
    have hpow := pow_le_pow_of_le_one hx.1.le hx.2 ht
    calc
      _ = ((n:ℝ)+1) * (multiplier p ^ t * (1-multiplier p)) := by simp [weight]
      _ ≤ ((n:ℝ)+1) * (multiplier p ^ (2*n) * (1-multiplier p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hx.2)) (by positivity)
      _ = multiplier p ^ n * (((n:ℝ)+1) * multiplier p ^ n * (1-multiplier p)) := by
        rw [two_mul, pow_add]; ring
      _ ≤ multiplier p ^ n := mul_le_of_le_one_right (pow_nonneg hx.1.le n)
        (scalar_damping _ hx.1.le hx.2 n)
  · rw [Set.indicator_of_notMem hp]
    have hE : time p ≤ 0 := le_of_not_gt hp
    simp [multiplier, weight, max_eq_left hE]

/-- Applies, in its finite-word scope, to the native positive-energy heat
bound M/n². The same M controls all t≥2n and all phases where that bound holds. -/
theorem cubic_difference_of_inverse_square (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (M : ℝ) (n t : ℕ) (hn : 1 ≤ n) (ht : 2*n ≤ t)
    (h : positiveHeat μ n ≤ M / (n:ℝ)^2) :
    ((n:ℝ)+1) * (n:ℝ)^2 * (heat μ t - heat μ (t+1)) ≤ M := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := (difference_le_positive_heat μ n t ht).trans h
  have bound := (le_div_iff₀ (sq_pos_of_pos hp)).mp hh
  linarith

/-- Descent of the spectral support bound to a given phase, allowing the
cutoff in physical time and the prefactor to depend on the test. -/
theorem band_null_of_phase_average {I : Type*} [TopologicalSpace I] [CompactSpace I]
    [MeasurableSpace I] [BorelSpace I] (π : Measure I) [IsFiniteMeasure π] [π.IsOpenPosMeasure]
    (M : I → Measure Spacetime) [∀ i, IsFiniteMeasure (M i)] (m : ℝ)
    (hc : ∀ n, Continuous (fun i => heat (M i) n))
    (havg : ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, (Real.exp m)^n *
      ((∫ i, heat (M i) n ∂π) - ∫ i, heat (M i) (n+1) ∂π) ≤ B) (i : I) :
    M i {p | 0 < time p ∧ time p < m} = 0 := by
  apply band_null_of_bounded_profile
  refine ⟨profile (M i) m 0, fun n => ?_⟩
  apply antitone_of_bounded_mean π (fun n j => profile (M j) m n)
    (fun n => continuous_const.mul ((hc n).sub (hc (n+1))))
    (fun n j => profile_nonneg ..) (fun n j => profile_convex ..) ?_ i (Nat.zero_le n)
  obtain ⟨B,hB⟩ := havg
  refine ⟨B,hB.mono ?_⟩
  intro k hk
  simpa only [profile, integral_const_mul, integral_sub
    ((hc k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc (k+1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] using hk

/-- The heat moments averaged over the characters suffice. No individual
exponential decay is required in the hypotheses. -/
theorem band_of_phase_average {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (R : T.Reconstructed) (m : ℝ)
    (M : List (T.labels.carrier × YangMills.TestFunction) → T.Character → Measure Spacetime)
    [∀ w i, IsFiniteMeasure (M w i)]
    (hs : ∀ w, M w T.selected = T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1)
    (hc : ∀ w n, Continuous (fun i => heat (M w i) n))
    (havg : ∀ w, ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, (Real.exp m)^n *
      ((∫ i, heat (M w i) n ∂T.phaseMeasure) - ∫ i, heat (M w i) (n+1) ∂T.phaseMeasure) ≤ B) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  let : IsProbabilityMeasure T.phaseMeasure := R.normalized
  let : T.phaseMeasure.IsOpenPosMeasure := R.fullSupport
  apply YangMillsInfrared.projection_zero_of_contraction T R m
  intro w
  apply YangMillsInfrared.contraction_of_band_null
  rw [← hs w]
  exact band_null_of_phase_average T.phaseMeasure (M w) m (hc w) (havg w) T.selected

/-- A signed separated test of the original finite Wilson configurations. -/
structure WilsonProbe {g : GaugeGroup} (C : WilsonFamily g) where
  arity : ℕ
  tokens : Fin arity → C.Token
  test : WilsonFamily.SeparatedTest arity

def WilsonProbe.finiteReading {g : GaugeGroup} {C : WilsonFamily g} (a : WilsonProbe C) (N p : ℕ) : ℝ :=
  (C.smear N p a.tokens a.test).re

def WilsonProbe.limitReading {g : GaugeGroup} {C : WilsonFamily g} (a : WilsonProbe C)
    (T : Hierarchy C) : ℝ :=
  (∫ x, a.test x * T.correlation none (T.project ∘ a.tokens) x).re

/-- The mesh limit is taken first at each suitable physical volume. Both
cutoff thresholds can depend on the specified test and physical time. -/
theorem WilsonProbe.limit_le {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {T : Hierarchy C} (P : T.Properties order) (a : WilsonProbe C) (s B : ℝ)
    (h : ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, s * a.finiteReading N (order k) ≤ B) :
    s * a.limitReading T ≤ B := by
  obtain ⟨hs,row,hrow,hl⟩ := P.wilson a.arity a.tokens a.test
  apply le_of_tendsto (tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp hl))
  filter_upwards [hs,h] with k hk hN
  exact le_of_tendsto (tendsto_const_nhds.mul
    (Complex.continuous_re.continuousAt.tendsto.comp (hrow _ hk))) hN

def WilsonProbe.phaseReading {g : GaugeGroup} {C : WilsonFamily g} (a : WilsonProbe C)
    (T : Hierarchy C) (i : T.Character) : ℝ :=
  (∫ x, a.test x * T.correlation (some i) (T.project ∘ a.tokens) x).re

/-- Fubini applies the actual site mixture identity on the separated support
of the test. The signed spatial/phase integral must be absolutely integrable. -/
theorem WilsonProbe.mixture {g : GaugeGroup} {C : WilsonFamily g} (a : WilsonProbe C)
    (T : Hierarchy C) (R : T.Reconstructed)
    (hi : Integrable (fun z : Points a.arity × T.Character =>
      a.test z.1 * T.correlation (some z.2) (T.project ∘ a.tokens) z.1)
      (volume.prod T.phaseMeasure)) :
    (∫ i, a.phaseReading T i ∂T.phaseMeasure) = a.limitReading T := by
  let : IsProbabilityMeasure T.phaseMeasure := R.normalized
  let F (x : Points a.arity) (i : T.Character) :=
    a.test x * T.correlation (some i) (T.project ∘ a.tokens) x
  have hswap := integral_integral_swap (f := F) hi
  have houter : Integrable (fun i => ∫ x, F x i) T.phaseMeasure := hi.integral_prod_right
  change (∫ i, (∫ x, F x i).re ∂T.phaseMeasure) = Complex.re _
  have hre : (∫ i, (∫ x, F x i).re ∂T.phaseMeasure) = (∫ i, ∫ x, F x i ∂volume ∂T.phaseMeasure).re := integral_re houter
  rw [hre, ← hswap]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards with x
  unfold F
  rw [integral_const_mul]
  by_cases hx : x ∈ WilsonFamily.separated a.arity
  · rw [R.mixture _ x hx]
  · have hz : a.test x = 0 := Function.notMem_support.mp (fun h => hx (a.test.tsupport_subset (subset_closure h)))
    simp [hz]

/-- Vanishing diagonal measures on a total family kill the PVM on the full
Hilbert space; the family need not itself be closed under field insertions. -/
theorem projection_zero_of_total {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {J : Type*} (v : J → H.carrier) (hd : Dense (Submodule.span ℂ (Set.range v) : Set H.carrier))
    (B : Set Spacetime) (hm : MeasurableSet B) (hz : ∀ j, E.diagonal (v j) B = 0) :
    E.projection B = 0 := by
  let P := E.projection B
  have hker : Submodule.span ℂ (Set.range v) ≤ P.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    change P (v j) = 0
    have hi := E.intersection hm hm
    rw [Set.inter_self] at hi
    have hid : P (P (v j)) = P (v j) := DFunLike.congr_fun hi (v j)
    have h := P.adjoint_inner_left (P (v j)) (v j)
    rw [show P.adjoint = P from E.selfAdjoint hm, hid,
      ← E.diagonalIdentity hm] at h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simpa only [Measure.real, hz j, ENNReal.toReal_zero, Complex.ofReal_zero] using h
  apply ContinuousLinearMap.ext
  intro x
  exact closure_minimal (show (Submodule.span ℂ (Set.range v) : Set H.carrier) ⊆ P.ker from hker)
    P.isClosed_ker (hd x)

/-- Mesh, volume, and probe approximation limits, in that order. A common
infrared exponent on finite unselected readings for a total family suffices.
The identification of the limiting readings with the averaged heat differences
is explicit; it is not part of the abstract site reconstruction axioms. -/
theorem band_of_unselected_wilson {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (P : T.Properties order) (m : ℝ)
    {J : Type*} (v : J → T.H.carrier) (hd : Dense (Submodule.span ℂ (Set.range v) : Set T.H.carrier))
    (M : J → T.Character → Measure Spacetime) [∀ j i, IsFiniteMeasure (M j i)]
    (hs : ∀ j, M j T.selected = T.theory.energyMomentum.diagonal (v j))
    (hc : ∀ j n, Continuous (fun i => heat (M j i) n))
    (A : J → ℕ → ℕ → WilsonProbe C)
    (represents : ∀ j n, Tendsto (fun b => (A j n b).limitReading T) atTop
      (𝓝 ((∫ i, heat (M j i) n ∂T.phaseMeasure) - ∫ i, heat (M j i) (n+1) ∂T.phaseMeasure)))
    (finite_bound : ∀ j, ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, ∀ᶠ b : ℕ in atTop,
      ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        Real.exp m ^ n * (A j n b).finiteReading N (order k) ≤ B) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  let : IsProbabilityMeasure T.phaseMeasure := P.reconstruction.normalized
  let : T.phaseMeasure.IsOpenPosMeasure := P.reconstruction.fullSupport
  have ht : Measurable time := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable
  apply projection_zero_of_total _ v hd _ ((measurableSet_lt measurable_const ht).inter
    (measurableSet_lt ht measurable_const))
  intro j
  rw [← hs j]
  apply band_null_of_phase_average T.phaseMeasure (M j) m (hc j) _ T.selected
  obtain ⟨B,hB⟩ := finite_bound j
  refine ⟨B,hB.mono ?_⟩
  intro n hn
  apply le_of_tendsto (tendsto_const_nhds.mul (represents j n))
  exact hn.mono (fun b hb => (A j n b).limit_le P _ B hb)

/-- A positive-radius average centered at i₀ can be used at each long time.
The radius may shrink at a word-dependent rate. No atom at i₀ is needed. -/
def LocalBound {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I] (π : Measure I)
    (i₀ : I) (a : ℕ → I → ℝ) : Prop :=
  ∃ (C : ℝ) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
    ∃ᶠ n : ℕ in atTop, (∫ i in Metric.ball i₀ (r n), a n i ∂π) ≤ C * π.real (Metric.ball i₀ (r n))

theorem antitone_iff_local_bound {I : Type*} [PseudoMetricSpace I] [CompactSpace I]
    [MeasurableSpace I] [BorelSpace I] (π : Measure I) [IsFiniteMeasure π] [π.IsOpenPosMeasure]
    (a : ℕ → I → ℝ) (hc : ∀ n, Continuous (a n)) (hn : ∀ n i, 0 ≤ a n i)
    (hconv : ∀ n i, a (n+1) i - a n i ≤ a (n+2) i - a (n+1) i) (i₀ : I) :
    Antitone (fun n => a n i₀) ↔ LocalBound π i₀ a := by
  have hint (n : ℕ) : Integrable (a n) π :=
    (hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · intro hmono
    let C := a 0 i₀ + 1
    have sep (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ Metric.ball i₀ δ ⊆ {i | a n i < C} := by
      apply Metric.mem_nhds_iff.mp
      exact (isOpen_lt (hc n) continuous_const).mem_nhds ((hmono (Nat.zero_le n)).trans_lt (by dsimp [C]; linarith))
    choose δ hd he using sep
    let r (n : ℕ) := min (δ n) (1/((n:ℝ)+1))
    refine ⟨C,r,fun n => lt_min (hd n) (by positivity), ?_, Frequently.of_forall ?_⟩
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f := r) (g := fun _ => (0:ℝ))
        (h := fun n : ℕ => 1/((n:ℝ)+1)) tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      · intro n; exact le_min (hd n).le (by positivity)
      · intro n; exact min_le_right ..
    · intro n
      calc
        _ ≤ ∫ _i in Metric.ball i₀ (r n), C ∂π := by
          apply integral_mono_ae (hint n).integrableOn (integrable_const _)
          filter_upwards [ae_restrict_mem (μ := π) Metric.isOpen_ball.measurableSet] with j hj
          exact (he n (Metric.ball_subset_ball (min_le_left ..) hj)).le
        _ = _ := by simp [mul_comm]
  · rintro ⟨C,r,hr,hlim,hb⟩
    apply antitone_nat_of_succ_le
    intro n
    by_contra! hpos
    let δ := (a (n+1) i₀ - a n i₀)/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hnbr : {i | δ < a (n+1) i - a n i} ∈ 𝓝 i₀ := by
      apply (isOpen_lt continuous_const ((hc (n+1)).sub (hc n))).mem_nhds
      change δ < a (n+1) i₀ - a n i₀
      dsimp [δ]; linarith
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hnbr
    obtain ⟨K,hK⟩ := exists_nat_gt (C/δ)
    have hrad : ∀ᶠ t in atTop, r t < ε := hlim.eventually (gt_mem_nhds hε)
    obtain ⟨t,ht,hsmall,hlarge⟩ := (hb.and_eventually (hrad.and (eventually_ge_atTop (n+K)))).exists
    let B := Metric.ball i₀ (r t)
    have mass : 0 < π.real B := ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos π ⟨i₀, Metric.mem_ball_self (hr t)⟩).ne' (measure_ne_top _ _)
    have lower : ((K:ℝ)*δ) * π.real B ≤ ∫ j in B, a t j ∂π := by
      calc
        _ = ∫ _j in B, (K:ℝ)*δ ∂π := by simp [mul_comm]
        _ ≤ _ := by
          apply integral_mono_ae (integrable_const _) (hint t).integrableOn
          filter_upwards [ae_restrict_mem (μ := π) (s := B) Metric.isOpen_ball.measurableSet] with j hj
          have hj' := he (Metric.ball_subset_ball hsmall.le hj)
          have hdom : δ ≤ max (a (n+1) j - a n j) 0 := (le_of_lt hj').trans (le_max_left ..)
          have hs := slope_le_future (fun k => a k j) (fun k => hn k j) (fun k => hconv k j) n (t-n)
          rw [show n+(t-n)=t by omega] at hs
          have hk : K ≤ t-n := by omega
          exact (mul_le_mul (Nat.cast_le.mpr hk) hdom hδ.le (Nat.cast_nonneg _)).trans hs
    exact (not_lt_of_ge (lower.trans ht)) (mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hK) mass)

theorem band_null_iff_profile_antitone (μ : Measure Spacetime) [IsFiniteMeasure μ] (m : ℝ) :
    μ {p | 0 < time p ∧ time p < m} = 0 ↔ Antitone (profile μ m) := by
  constructor
  · intro hz
    have hae : ∀ᵐ p ∂μ, ¬ (0 < time p ∧ time p < m) := by simpa [ae_iff] using hz
    apply antitone_nat_of_succ_le
    intro n
    rw [profile_integral, profile_integral]
    apply integral_mono_ae (weight_integrable ..) (weight_integrable ..)
    filter_upwards [hae] with p hp
    by_cases h : time p ≤ 0
    · simp [weight, multiplier, max_eq_left h]
    · have he := lt_of_not_ge h
      have hm : m ≤ time p := le_of_not_gt (fun hm => hp ⟨he,hm⟩)
      have hbase : Real.exp m * multiplier p ≤ 1 := by
        rw [multiplier, max_eq_right he.le, ← Real.exp_add, Real.exp_le_one_iff]
        linarith
      have hh := mul_le_of_le_one_right (weight_nonneg m n p) hbase
      convert hh using 1
      simp only [weight, pow_succ]
      ring
  · intro h
    exact band_null_of_bounded_profile μ m ⟨profile μ m 0,fun n => h (Nat.zero_le n)⟩

/-- This detects the band in the selected fibre only. The other fibres may
have positive low-energy mass arbitrarily close to the selected character. -/
theorem selected_band_iff_local_averages {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (R : T.Reconstructed) (m : ℝ)
    (M : List (T.labels.carrier × YangMills.TestFunction) → T.Character → Measure Spacetime)
    [∀ w i, IsFiniteMeasure (M w i)]
    (hs : ∀ w, M w T.selected = T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1)
    (hc : ∀ w n, Continuous (fun i => heat (M w i) n)) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
      ∀ w, LocalBound T.phaseMeasure T.selected (fun n i => profile (M w i) m n) := by
  let : IsProbabilityMeasure T.phaseMeasure := R.normalized
  let : T.phaseMeasure.IsOpenPosMeasure := R.fullSupport
  have heq (w) : LocalBound T.phaseMeasure T.selected (fun n i => profile (M w i) m n) ↔
      T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1 {p | 0 < time p ∧ time p < m} = 0 := by
    rw [← antitone_iff_local_bound T.phaseMeasure (fun n i => profile (M w i) m n)
      (fun n => continuous_const.mul ((hc w n).sub (hc w (n+1))))
      (fun n i => profile_nonneg ..) (fun n i => profile_convex ..),
      ← hs w, band_null_iff_profile_antitone]
  rw [YangMillsInfrared.band_iff_word_contractions T R m]
  constructor
  · intro h w
    exact (heq w).mpr (YangMillsInfrared.band_null_of_contraction _ _ (h w))
  · intro h w
    exact YangMillsInfrared.contraction_of_band_null _ _ ((heq w).mp (h w))

end
end YangMillsPhaseInfrared
