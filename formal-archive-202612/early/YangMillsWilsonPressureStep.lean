import YangMillsPlaquette

/-! A positive half-coupling comparison controls the actual finite Wilson mean. -/
namespace YangMillsWilsonPressureStep
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsPlaquette YangMillsReplica MeasureTheory
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem exponential_reading (C : WilsonFamily g) (β t : ℝ) :
    (∫ U : Configuration g l, Real.exp (t*wilsonEnergy U) ∂wilsonLaw g l β C.haar)
       = part C l (β-t) / part C l β := by
  rw [gibbs_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  unfold raw
  rw [← Real.exp_add]
  congr 1; ring

theorem pressure_face (C : WilsonFamily g) {β : ℝ} (hb : 0 ≤ β) (p : Face l) :
    (β/2) * (V l * ∫ U, cost U p ∂wilsonLaw g l β C.haar) ≤
      Real.log (part C l (β/2)) - Real.log (part C l β) := by
  let μ := wilsonLaw g l β C.haar
  let : IsProbabilityMeasure μ := law_probability C hb
  let X (U : Configuration g l) := β/2*wilsonEnergy U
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
  change Real.exp m ≤ ∫ U, Real.exp (β/2*wilsonEnergy U) ∂wilsonLaw g l β C.haar at hm
  rw [exponential_reading,show β-β/2 = β/2 by ring] at hm
  have hlog := Real.log_le_log (Real.exp_pos _) hm
  rw [Real.log_exp,Real.log_div (part_pos C l _).ne' (part_pos C l _).ne'] at hlog
  have hm' : m = β/2 * ∫ U, wilsonEnergy U ∂μ := integral_const_mul _ _
  rw [hm'] at hlog
  exact (mul_le_mul_of_nonneg_left (face_mean_le C hb p) (by linarith : 0 ≤ β/2)).trans hlog

/-- Explicit bookkeeping of the tree-gauge and open-stack exponents, for a
four-dimensional torus. The partition bounds are hypotheses of this lemma. -/
theorem tree_stack_difference {V A B h β mean : ℝ}
    (lo hi : ℝ)
    (hl : -A*V - (3/2:ℝ)*(3*V+1)*h ≤ lo)
    (hu : hi ≤ B*V - (3/2:ℝ)*(3*V-3)*h)
    (secant : β/2*V*mean ≤ hi-lo) :
    β/2*V*mean ≤ (A+B)*V + 6*h := by nlinarith

end
end YangMillsWilsonPressureStep
