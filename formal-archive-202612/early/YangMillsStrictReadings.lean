import YangMillsNullSlices
import YangMillsDampedGradient

namespace YangMillsStrictReadings
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsMomentumCovariance YangMillsLightfrontWindow YangMillsDampedGradient
open MeasureTheory Set Filter

noncomputable section
variable {H : HilbertSpace} {L : FieldLabels}

theorem ae_strict (T : WightmanTheory H L) (w : T.W0) (v : H.carrier) :
    ∀ᵐ p ∂T.energyMomentum.diagonal v, weight p < Real.exp (-1) := by
  have plusC : Continuous plus := (PiLp.continuous_apply 2 _ timeAxis).add (PiLp.continuous_apply 2 _ 0)
  have minusC : Continuous minus := (PiLp.continuous_apply 2 _ timeAxis).sub (PiLp.continuous_apply 2 _ 0)
  have lp := (zero_iff_null T.energyMomentum (isClosed_eq plusC (continuous_const (y := (2:ℝ)))).measurableSet).mp
    (YangMillsNullSlices.plus_level_zero T w (by norm_num)) v
  have lm := (zero_iff_null T.energyMomentum (isClosed_eq minusC (continuous_const (y := (2:ℝ)))).measurableSet).mp
    (YangMillsNullSlices.minus_level_zero T w (by norm_num)) v
  have ap : ∀ᵐ p ∂T.energyMomentum.diagonal v, plus p ≠ 2 := ae_iff.mpr (by simpa using lp)
  have am : ∀ᵐ p ∂T.energyMomentum.diagonal v, minus p ≠ 2 := ae_iff.mpr (by simpa using lm)
  have sup : ∀ᵐ p ∂T.energyMomentum.diagonal v, p ∈ (T.energyMomentum.diagonal v).support := Measure.support_mem_ae
  filter_upwards [sup,ap,am] with p hp ep em
  have cone := in_cone T w (mem_iUnion.mpr ⟨v,hp⟩)
  have bound : |p 0| ≤ time p := YangMillsAxialLorentz.axial_le_time cone
  by_cases h : time p=1
  · have lt : |p 0| < time p := by
      apply lt_of_le_of_ne bound
      intro e
      by_cases s : 0 ≤ p 0
      · rw [abs_of_nonneg s,h] at e
        apply ep
        unfold plus; rw [h,e]; norm_num
      · rw [abs_of_neg (lt_of_not_ge s),h] at e
        apply em
        unfold minus; linarith
    simpa only [weight,h,one_mul] using mul_lt_mul_of_pos_right lt (Real.exp_pos (-time p))
  · have ht := Real.add_one_lt_exp (show time p-1 ≠ 0 from sub_ne_zero.mpr h)
    calc
      weight p ≤ time p*Real.exp (-time p) := mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le
      _ < Real.exp (time p-1)*Real.exp (-time p) := mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Every nonzero physical state separately gives a strict inequality, even
when there is no common margin. -/
theorem individual_strict (T : WightmanTheory H L) (w : T.W0) {v : H.carrier} (hv : v ≠ 0) :
    (∫ p, (weight p)^2 ∂T.energyMomentum.diagonal v) < Real.exp (-1)^2 * ‖v‖^2 := by
  let μ := T.energyMomentum.diagonal v
  have mass : μ.real univ = ‖v‖^2 := YangMillsSpectralCompression.total_mass _ _
  have : NeZero μ := ⟨by
    intro h
    rw [h] at mass
    have npos := sq_pos_of_pos (norm_pos_iff.mpr hv)
    simpa using (show (0:ℝ) < (0:Measure Spacetime).real univ by linarith)⟩
  have strict : ∀ᵐ p ∂μ, (weight p)^2 < Real.exp (-1)^2 := by
    filter_upwards [ae_strict T w v] with p hp
    exact (sq_lt_sq₀ (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le).mpr hp
  have measurable : Continuous (fun p => (weight p)^2) :=
    ((PiLp.continuous_apply 2 _ 0).abs.mul (Real.continuous_exp.comp (PiLp.continuous_apply 2 _ timeAxis).neg)).pow 2
  have integ : Integrable (fun p => (weight p)^2) μ := by
    apply (integrable_const (μ := μ) (Real.exp (-1)^2)).mono' measurable.aestronglyMeasurable
    filter_upwards [strict] with p hp
    change ‖(weight p)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (weight p))]
    exact hp.le
  have hle := strict.mono fun _ h => h.le
  have hh := integral_mono_ae integ (integrable_const _) hle
  have ne : (∫ p, (weight p)^2 ∂μ) ≠ ∫ _, Real.exp (-1)^2 ∂μ := by
    intro he
    have eq := (integral_eq_iff_of_ae_le integ (integrable_const _) hle).mp he
    obtain ⟨p,hp,hq⟩ := (eq.and strict).exists
    exact (ne_of_lt hq) hp
  simpa only [integral_const,mass,smul_eq_mul,mul_comm] using lt_of_le_of_ne hh ne
end
end YangMillsStrictReadings
