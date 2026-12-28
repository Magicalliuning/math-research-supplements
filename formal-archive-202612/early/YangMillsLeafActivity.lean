import YangMillsSurface

namespace YangMillsLeafActivity
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut
open YangMillsResponse MeasureTheory Filter Set
open scoped Topology
noncomputable section
variable {g : GaugeGroup}

def w (β : ℝ) (z : g.image) := Real.exp (-β * penalty z)
def mass (C : WilsonFamily g) (β : ℝ) := ∫ z, w β z ∂C.haar
def ratio (C : WilsonFamily g) (β : ℝ) (z : g.image) := w β z / mass C β
def overlap (C : WilsonFamily g) (β : ℝ) := ∫ z, min (ratio C β z) 1 ∂C.haar

private theorem cw (β : ℝ) : Continuous (w (g := g) β) :=
  Real.continuous_exp.comp (continuous_const.mul penalty_cont)

theorem mass_pos (C : WilsonFamily g) (β : ℝ) : 0 < mass C β := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  exact integral_exp_pos (compact_int C.haar (cw β))

private theorem lower (C : WilsonFamily g) {a : ℝ} (ha : 0 < a) :
    ∃ v : ℝ, 0 < v ∧ ∀ β : ℝ, 0 ≤ β → v * Real.exp (-β*a/2) ≤ mass C β := by
  let B := {z : g.image | penalty z < a/2}
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : CompactSpace g.image := compact_image g
  have hb : IsOpen B := isOpen_lt penalty_cont continuous_const
  have hn : B.Nonempty := ⟨1, by change penalty (1:g.image) < a/2; rw [penalty_one]; positivity⟩
  refine ⟨C.haar.real B, ENNReal.toReal_pos (hb.measure_pos C.haar hn).ne' (measure_ne_top _ _), ?_⟩
  intro β hβ
  have hi := compact_int C.haar (cw (g := g) β)
  calc
    _ = ∫ _ in B, Real.exp (-β*a/2) ∂C.haar := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ z in B, w β z ∂C.haar := by
      apply setIntegral_mono_on (integrable_const _) hi.integrableOn hb.measurableSet
      intro z hz
      apply Real.exp_le_exp.mpr
      change penalty z < a/2 at hz
      nlinarith [mul_nonneg hβ (sub_nonneg.mpr hz.le)]
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => (Real.exp_pos _).le) hi

/-- The overlap of the normalized one-face Wilson weight and Haar vanishes for every
simple group as the bare coupling grows. -/
theorem small_overlap (C : WilsonFamily g) (hg : g.IsSimple) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ β : ℝ, B ≤ β → overlap C β < ε := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  obtain ⟨k,hk⟩ := ((haar_probe_zero C hg).eventually_lt_const
    (show 0 < ε / (2*Real.exp 1) by positivity)).exists
  let a := 1/((k:ℝ)+1)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨v,hv,hl⟩ := lower C ha
  have hlim : Tendsto (fun β : ℝ => Real.exp (-(β*(a/2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (by positivity : 0 < a/2))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hlim.eventually_lt_const (show 0 < ε/2*v by positivity))
  refine ⟨max 0 B, fun β hb => ?_⟩
  have hβ : 0 ≤ β := (le_max_left ..).trans hb
  let tail := Real.exp (-(β*(a/2))) / v
  have htail : tail < ε/2 := (div_lt_iff₀ hv).mpr (hB β ((le_max_right ..).trans hb))
  have cr : Continuous (ratio C β) := (cw β).div_const _
  have pt (z : g.image) : min (ratio C β z) 1 ≤ Real.exp 1 * probe k z + tail := by
    by_cases h : penalty z < a
    · have hka : (k:ℝ)*a ≤ 1 := by
        dsimp [a]
        rw [← div_eq_mul_one_div,div_le_one (by positivity)]
        linarith
      have h1 : 1 ≤ Real.exp 1 * probe k z := by
        unfold probe
        rw [← Real.exp_add,Real.one_le_exp_iff]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr h.le)]
      exact (min_le_right ..).trans (h1.trans (le_add_of_nonneg_right (div_nonneg (Real.exp_pos _).le hv.le)))
    · have hwr : ratio C β z ≤ tail := by
        unfold ratio tail w
        apply (div_le_div_iff₀ (mass_pos C β) hv).mpr
        have h1 : Real.exp (-β*penalty z) ≤ Real.exp (-β*a) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_gt h) (neg_nonpos.mpr hβ))
        calc
          _ ≤ Real.exp (-β*a)*v := mul_le_mul_of_nonneg_right h1 hv.le
          _ = Real.exp (-(β*(a/2))) * (v*Real.exp (-β*a/2)) := by
            rw [← mul_left_comm v, ← Real.exp_add]
            ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left (hl β hβ) (Real.exp_pos _).le
      exact (min_le_left ..).trans (hwr.trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (probe_bounds k z).1)))
  have hi := integral_mono (compact_int C.haar (cr.min continuous_const))
    (compact_int C.haar ((continuous_const.mul (probe_cont k)).add continuous_const)) pt
  change overlap C β ≤ ∫ z, Real.exp 1 * probe k z + tail ∂C.haar at hi
  rw [integral_add ((compact_int C.haar (probe_cont k)).const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hi
  have hk' := (lt_div_iff₀ (by positivity)).mp hk
  linarith

theorem activity_norm (C : WilsonFamily g) (β : ℝ) :
    (∫ z, |ratio C β z-1| ∂C.haar) = 2 - 2 * overlap C β := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  have cr : Continuous (ratio C β) := (cw β).div_const _
  have ir := compact_int C.haar cr
  have im : Integrable (fun z => min (ratio C β z) 1) C.haar := compact_int C.haar (cr.min continuous_const)
  have h1 : (∫ z, ratio C β z ∂C.haar) = 1 := by
    unfold ratio
    rw [integral_div]; exact div_self (mass_pos C β).ne'
  have hp (z : g.image) : |ratio C β z-1| = (ratio C β z + 1) - 2*min (ratio C β z) 1 := by
    rcases le_total (ratio C β z) 1 with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [hp]
  have ia : Integrable (fun z => ratio C β z + 1) C.haar := ir.add (integrable_const _)
  have ib : Integrable (fun z => 2 * min (ratio C β z) 1) C.haar := im.const_mul _
  rw [integral_sub ia ib,integral_add ir (integrable_const (1:ℝ)),
    integral_const_mul,integral_const,probReal_univ,one_smul,h1]
  norm_num [overlap]

theorem running_activity (C : WilsonFamily g) (hg : g.IsSimple) (W : WilsonRegularity C)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ p,
    2-ε < ∫ z, |ratio C (C.beta N p) z-1| ∂C.haar := by
  obtain ⟨B,hB⟩ := small_overlap C hg (show 0 < ε/2 by positivity)
  filter_upwards [YangMillsInfrared.beta_eventually_exceeds W B] with N hN
  intro p
  rw [activity_norm]
  linarith [hB _ (hN p).le]
end
end YangMillsLeafActivity
