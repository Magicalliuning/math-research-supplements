import YangMillsCycleFourier

namespace YangMillsConditionalTests
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Filter YangMillsCycle YangMillsCut YangMillsResponse
open scoped BigOperators
noncomputable section

/-- The first frozen Wilson pivot supplies the L2 smoothing in the path
bound, independently of the volume and of the frozen links. -/
theorem density_square {g : GaugeGroup} {l : ℕ+} (C : WilsonFamily g)
    (U : Configuration g l) (e : YangMillsWilsonLink.Edge l) {β : ℝ} (hb : 0 ≤ β) :
    (∫ z, (conditional C U e β z)^2 ∂C.haar) ≤ Real.exp (12*β) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have ri := compact_int C.haar (conditional_cont C U e β)
  have h (z : g.image) : conditional C U e β z ≤ Real.exp (12*β) := by
    simpa only [conditional,abs_of_nonneg hb] using (YangMillsWilsonConditional.linkDensity_bounds C.haar U e β z).2
  have ii : Integrable (fun z => (conditional C U e β z)^2) C.haar := compact_int C.haar ((conditional_cont C U e β).pow 2)
  have bd := integral_mono ii (ri.const_mul (Real.exp (12*β)))
    (fun z => by simpa only [pow_two] using mul_le_mul_of_nonneg_right (h z) (conditional_pos C U e β z).le)
  rwa [integral_const_mul,conditional_one,mul_one] at bd

/-- A bounded test of an arbitrary measurable processing of joint path
holonomies can use its range width, since both densities have mass one. -/
theorem centered_test {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r D : X → ℝ) (ir : Integrable r μ) (iD : Integrable D μ)
    (ird : Integrable (fun x => r x * D x) μ) (mass : (∫ x, r x ∂μ) = 1)
    {B : ℝ} (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 2*B) :
    |(∫ x, r x*D x ∂μ)-(∫ x, D x ∂μ)| ≤ B * ∫ x, |r x-1| ∂μ := by
  have il : Integrable (fun x => r x-1) μ := ir.sub (integrable_const 1)
  have sub : (∫ x, r x-1 ∂μ) = 0 := by
    rw [integral_sub ir (integrable_const 1),integral_const,probReal_univ,one_smul,mass,sub_self]
  have h (x : X) : ‖(r x-1)*(D x-B)‖ ≤ B*|r x-1| := by
    have t : |D x-B| ≤ B := abs_le.mpr ⟨by linarith [(hD x).1],by linarith [(hD x).2]⟩
    rw [Real.norm_eq_abs,abs_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left t (abs_nonneg _)
  have bd := norm_integral_le_of_norm_le (μ := μ) (il.abs.const_mul B) (Eventually.of_forall h)
  have eqn (x) : (r x-1)*(D x-B) = (r x*D x-D x) - (r x-1)*B := by ring
  simp_rw [eqn] at bd
  have dif : Integrable (fun x => r x * D x - D x) μ := ird.sub iD
  rwa [integral_sub dif (il.mul_const B),integral_sub ird iD,integral_mul_const,sub,zero_mul,sub_zero,
    integral_const_mul,Real.norm_eq_abs] at bd

end
end YangMillsConditionalTests
