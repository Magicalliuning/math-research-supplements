import YangMillsTimeSusceptibility
namespace YangMillsResponseWitness
open YangMillsShiftedResolvent MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

def density (b E : ℝ) := ENNReal.ofReal (b^2*E*Real.exp (-(b*E)))
def spectrum (b : ℝ) : Measure ℝ := (volume.restrict (Ioi (0:ℝ))).withDensity (density b)

private theorem density_meas (b : ℝ) : Measurable (density b) := by unfold density; fun_prop

/-- A normalized family of positive spectral measures whose zeroth temporal integral
can be arbitrarily small even though every positive-energy window above zero is occupied. -/
theorem correlation {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (∫⁻ E, ENNReal.ofReal (Real.exp (-(t*E))) ∂spectrum b) = ENNReal.ofReal ((b/(b+t))^2) := by
  unfold spectrum
  rw [lintegral_withDensity_eq_lintegral_mul _ (density_meas b) (by fun_prop)]
  calc
    _ = ∫⁻ E in Ioi (0:ℝ), ENNReal.ofReal (b^2) * ENNReal.ofReal (E^1*Real.exp (-((b+t)*E))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with E hE
      change ENNReal.ofReal (b^2*E*Real.exp (-(b*E))) * ENNReal.ofReal (Real.exp (-(t*E))) = _
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg b) hE.le) (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (sq_nonneg b),mul_assoc (b^2*E),← Real.exp_add,pow_one]
      congr 1
      rw [add_mul,neg_add]
      ring
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,gamma_kernel 1 (by linarith : 0 < b+t),
        ← ENNReal.ofReal_mul (sq_nonneg b)]
      congr 1
      simp [div_eq_mul_inv,mul_pow]

theorem normalized {b : ℝ} (hb : 0 < b) : IsProbabilityMeasure (spectrum b) := by
  constructor
  simpa [hb.ne'] using correlation (t := 0) hb le_rfl

theorem static {b : ℝ} (hb : 0 < b) :
    (∫⁻ E, ENNReal.ofReal E⁻¹ ∂spectrum b) = ENNReal.ofReal b := by
  unfold spectrum
  rw [lintegral_withDensity_eq_lintegral_mul _ (density_meas b) (by fun_prop)]
  calc
    _ = ∫⁻ E in Ioi (0:ℝ), ENNReal.ofReal (b^2) * ENNReal.ofReal (E^0*Real.exp (-(b*E))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with E hE
      change ENNReal.ofReal (b^2*E*Real.exp (-(b*E))) * ENNReal.ofReal E⁻¹ = _
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg b) hE.le) (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (sq_nonneg b),pow_zero,one_mul]
      congr 1
      field_simp [(show 0 < E from hE).ne']
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,gamma_kernel 0 hb,
        ← ENNReal.ofReal_mul (sq_nonneg b)]
      congr 1
      simp [hb.ne',sq,div_eq_mul_inv]

theorem every_band {b m : ℝ} (hb : 0 < b) (hm : 0 < m) : 0 < spectrum b (Ioo 0 m) := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have h := (withDensity_apply_eq_zero (density_meas b)).mp hz
  have sub : Ioo 0 m ⊆ {E | density b E ≠ 0} := fun E hE =>
    (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (sq_pos_of_pos hb) hE.1) (Real.exp_pos _))).ne'
  rw [inter_eq_right.mpr sub,Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (fun E hE => hE.1)] at h
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hm)).ne' h

/-- Even an arbitrarily long finite list of normalized shifted-resolvent tests
can be arbitrarily small for one probability measure with no positive gap. -/
theorem finite_tests {s m ε : ℝ} (hs : 0 < s) (hm : 0 < m) (hε : 0 < ε) (N : ℕ) :
    ∃ b : ℝ, 0 < b ∧ IsProbabilityMeasure (spectrum b) ∧
      (∀ a : ℝ, 0 < a → 0 < spectrum b (Ioo 0 a)) ∧
      ∀ n ≤ N, (∫⁻ E, ENNReal.ofReal (((s+m)/(s+E))^(n+1)) ∂spectrum b) < ENNReal.ofReal ε := by
  let r := (s+m)/s
  let K := (s+m)*r^N
  have hr : 1 ≤ r := (one_le_div hs).mpr (by linarith)
  have hK : 0 < K := mul_pos (add_pos hs hm) (pow_pos (zero_lt_one.trans_le hr) _)
  let b := ε/(2*K)
  have hb : 0 < b := div_pos hε (by positivity)
  refine ⟨b,hb,normalized hb,fun _ ha => every_band hb ha,?_⟩
  intro n hn
  have ae : ∀ᵐ E ∂spectrum b, 0 < E := by
    apply (ae_withDensity_iff (density_meas b)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with E hE
    exact fun _ => hE
  calc
    _ ≤ ∫⁻ E, ENNReal.ofReal K * ENNReal.ofReal E⁻¹ ∂spectrum b := by
      apply lintegral_mono_ae
      filter_upwards [ae] with E hE
      rw [← ENNReal.ofReal_mul hK.le]
      apply ENNReal.ofReal_le_ofReal
      let x := (s+m)/(s+E)
      have hx : 0 ≤ x := (div_pos (add_pos hs hm) (add_pos hs hE)).le
      have h1 : x ≤ r := div_le_div_of_nonneg_left (add_pos hs hm).le hs (by linarith)
      have h2 : x ≤ (s+m)*E⁻¹ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (add_pos hs hm).le hE (by linarith)
      have h3 := (pow_le_pow_left₀ hx h1 n).trans (pow_le_pow_right₀ hr hn)
      change x^(n+1) ≤ _
      rw [pow_succ]
      exact (mul_le_mul h3 h2 hx (pow_nonneg (by linarith) N)).trans_eq (by dsimp [K]; ring)
    _ = ENNReal.ofReal (K*b) := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,static hb,ENNReal.ofReal_mul hK.le]
    _ < _ := by
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
      dsimp [b]
      field_simp
      linarith

end
end YangMillsResponseWitness
