import YangMillsWilsonPressureStep
import YangMillsBoxPressure
namespace YangMillsNativePressureWindow
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsPlaquette YangMillsReplica MeasureTheory
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

/-- Jensen at an arbitrary signed change of coupling in the
original periodic Wilson law. -/
theorem signed_chord (C : WilsonFamily g) {β : ℝ} (hb : 0 ≤ β) (t : ℝ) :
    t*(∫ U : Configuration g l, wilsonEnergy U ∂wilsonLaw g l β C.haar) ≤
      Real.log (part C l (β-t)) - Real.log (part C l β) := by
  let μ := wilsonLaw g l β C.haar
  let : IsProbabilityMeasure μ := law_probability C hb
  let X (U : Configuration g l) := t*wilsonEnergy U
  have cx : Continuous X := continuous_const.mul energy_cont
  let m := ∫ U, X U ∂μ
  have iX : Integrable X μ := law_int C hb cx
  have iXm : Integrable (fun U => X U-m) μ := iX.sub (integrable_const m)
  have eq1 : (∫ U, (X U-m)+1 ∂μ) = 1 := by
    rw [integral_add iXm (integrable_const 1),
      integral_sub iX (integrable_const m)]
    simp [m]
  have hh := integral_mono (μ := μ) (law_int C hb ((cx.sub continuous_const).add continuous_const))
    (law_int C hb (Real.continuous_exp.comp (cx.sub continuous_const)))
    (fun U => Real.add_one_le_exp (X U-m))
  change (∫ U, (X U-m)+1 ∂μ) ≤ ∫ U, Real.exp (X U-m) ∂μ at hh
  rw [eq1] at hh
  have fact : (∫ U, Real.exp (X U-m) ∂μ) = Real.exp (-m) * ∫ U, Real.exp (X U) ∂μ := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    rw [integral_mul_const, mul_comm]
  rw [fact] at hh
  have hm : Real.exp m ≤ ∫ U, Real.exp (X U) ∂μ := by
    calc
      _ = Real.exp m * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc,← Real.exp_add]; simp
  change Real.exp m ≤ ∫ U, Real.exp (t*wilsonEnergy U) ∂wilsonLaw g l β C.haar at hm
  rw [YangMillsWilsonPressureStep.exponential_reading] at hm
  have hlog := Real.log_le_log (Real.exp_pos _) hm
  rw [Real.log_exp,Real.log_div (part_pos C l _).ne' (part_pos C l _).ne'] at hlog
  have hm' : m = t * ∫ U, wilsonEnergy U ∂μ := integral_const_mul _ _
  rw [hm'] at hlog

  exact hlog

/-- Two comparisons of actual Wilson partitions control the actual
mean action, including an explicit error for a nonzero step. -/
theorem pressure_window (C : WilsonFamily g) {β h k ε : ℝ} (hb : 0 ≤ β)
    (hp : 0 < h) (hk : 0 ≤ k)
    (pl : Real.log (part C l (β-h*β)) - Real.log (part C l β) ≤ k*(h+2*h^2)+ε)
    (pr : Real.log (part C l (β+h*β)) - Real.log (part C l β) ≤ -k*(h-h^2)+ε) :
    |β*(∫ U : Configuration g l, wilsonEnergy U ∂wilsonLaw g l β C.haar)-k| ≤ 2*k*h+ε/h := by
  have a := signed_chord (l:=l) C hb (h*β)
  have b := signed_chord (l:=l) C hb (-(h*β))
  rw [sub_neg_eq_add] at b
  apply YangMillsBoxPressure.energy_squeeze hp hk _ _ pl pr
  · simpa only [mul_assoc] using a
  · simpa only [neg_mul,mul_assoc] using b

end
end YangMillsNativePressureWindow
