import YangMillsSpectralCompression
import YangMillsLightfrontWindow
import YangMillsPhaseInfrared

namespace YangMillsThreeTimesGap
open MeasureTheory YangMillsSpectralCompression YangMillsMomentumCovariance YangMillsLightfrontWindow
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPhaseInfrared (multiplier heat)
noncomputable section
variable {H : HilbertSpace}

/-- In one physical time unit the three heat readings are equivalent
to exactly the requested open spectral band for the given full PVM. -/
theorem gap_iff_three_heats (P : EnergyMomentumMeasure H) {m : ℝ} (hm : 0 < m) :
    P.projection {p | 0 < time p ∧ time p < m} = 0 ↔
    ∀ v : H.carrier, heat (P.diagonal v) 1 - heat (P.diagonal v) 2 ≤
      Real.exp (-m)*(heat (P.diagonal v) 0 - heat (P.diagonal v) 1) := by
  let a := Real.exp (-m)
  let F := fun p : Spacetime => (1-multiplier p)*(multiplier p-a)
  have ac : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have apos : 0 < a := Real.exp_pos _
  have bounds (p : Spacetime) : 0 < multiplier p ∧ multiplier p ≤ 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left ..))⟩
  have ct : Continuous multiplier := Real.continuous_exp.comp
    (continuous_const.max (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis)).neg
  have hc : Continuous F := (continuous_const.sub ct).mul (ct.sub continuous_const)
  have integr (v : H.carrier) (n : ℕ) : Integrable (fun p => multiplier p ^ n) (P.diagonal v) := by
    apply (integrable_const (μ := P.diagonal v) (1:ℝ)).mono' (ct.pow n).aestronglyMeasurable
    exact .of_forall fun p => by
      change ‖multiplier p ^ n‖ ≤ 1
      rw [Real.norm_of_nonneg (pow_nonneg (bounds p).1.le _)]
      exact pow_le_one₀ (bounds p).1.le (bounds p).2
  have hi (v : H.carrier) : Integrable F (P.diagonal v) := by
    apply (integrable_const (μ := P.diagonal v) (1:ℝ)).mono' hc.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    change |(1-multiplier p)*(multiplier p-a)| ≤ 1
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (bounds p).2)]
    exact mul_le_one₀ (by linarith [(bounds p).1]) (abs_nonneg _) (abs_le.mpr ⟨by linarith [(bounds p).1],by linarith [(bounds p).2]⟩)
  have iffpos (p : Spacetime) : 0 < F p ↔ p ∈ band m := by
    have prod : 0 < F p ↔ multiplier p < 1 ∧ a < multiplier p := by
      dsimp [F]
      rw [mul_pos_iff]
      constructor
      · rintro (⟨u,v⟩|⟨u,_⟩)
        · exact ⟨by linarith,by linarith⟩
        · linarith [(bounds p).2]
      · rintro ⟨u,v⟩; exact Or.inl ⟨by linarith,by linarith⟩
    rw [prod]
    change (Real.exp (-max 0 (time p)) < 1 ∧ Real.exp (-m) < Real.exp (-max 0 (time p))) ↔ 0 < time p ∧ time p < m
    rw [Real.exp_lt_one_iff, Real.exp_lt_exp, neg_lt_zero, neg_lt_neg_iff, lt_max_iff, max_lt_iff]
    simp [hm]
  have iffread (v : H.carrier) : (∫ p, F p ∂P.diagonal v) =
      heat (P.diagonal v) 1 - heat (P.diagonal v) 2 -
        a*(heat (P.diagonal v) 0 - heat (P.diagonal v) 1) := by
    unfold heat
    rw [← integral_sub (integr v 0) (integr v 1), ← integral_const_mul,
      ← integral_sub (integr v 1) (integr v 2), ← integral_sub (f := fun p => multiplier p ^ 1 - multiplier p ^ 2)
      (g := fun p => a * (multiplier p ^ 0 - multiplier p ^ 1))
      ((integr v 1).sub (integr v 2)) (((integr v 0).sub (integr v 1)).const_mul a)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by dsimp [F]; ring
  have spec := readings_iff P F hc hi 0
  simp only [integral_zero] at spec
  change P.projection (band m) = 0 ↔ _
  rw [open_zero _ (band_open m)]
  constructor
  · intro empty v
    have h := spec.mpr (fun p hp => le_of_not_gt fun pos => empty p hp ((iffpos p).mp pos)) v
    rw [iffread] at h
    linarith
  · intro all p hp hband
    have h := spec.mp (fun v => by rw [iffread]; exact sub_nonpos.mpr (all v)) p hp
    exact (not_lt_of_ge h) ((iffpos p).mpr hband)
end
end YangMillsThreeTimesGap
