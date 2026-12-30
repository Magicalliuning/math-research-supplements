import YangMillsCutResponse
import YangMillsFreeCut
namespace YangMillsCut
open YangMillsResponse
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}
private def haarCost (C : WilsonFamily g) : ℂ := ∫ u, (penalty u : ℂ) ∂C.haar

private theorem num_face (C : WilsonFamily g) (β : ℝ) {m : Mask l} {p : Face l} (hp : p ∈ seams m)
    {F : Configuration g l → ℂ} (cf : Continuous F) (af : Away m F) :
    num (prior C l) (bulk β m) (seam m) 0 (F*observable p) =
      num (prior C l) (bulk β m) (seam m) 0 F * haarCost C := by
  let Q (U : Configuration g l) := (YangMillsResponse.weight (bulk β m) (seam m) 0 U : ℂ)*F U
  have cq : Continuous Q :=
    (Complex.continuous_ofReal.comp (weight_cont (bulk_cont β m) (seam_cont m) 0)).mul cf
  have aq : Away m Q := by
    intro U V h
    simp only [Q,YangMillsResponse.weight,zero_mul,sub_zero,bulk,away_side m true U V h,away_side m false U V h,af U V h]
  have h := free_face_test C hp Q cq aq (fun z => (penalty z:ℂ)) (Complex.continuous_ofReal.comp penalty_cont)
  exact (integral_congr_ae (Eventually.of_forall fun U => (mul_assoc _ _ _).symm)).trans h

private theorem avg_face (C : WilsonFamily g) (β : ℝ) {m : Mask l} {p : Face l} (hp : p ∈ seams m)
    {F : Configuration g l → ℂ} (cf : Continuous F) (af : Away m F) :
    tilt C β m 0 (F*observable p) = tilt C β m 0 F * haarCost C := by
  unfold tilt avg
  rw [num_face C β hp cf af]
  ring

theorem cut_face_mean (C : WilsonFamily g) (β : ℝ) {m : Mask l} {p : Face l} (hp : p ∈ seams m) :
    tilt C β m 0 (observable p) = ↑(∫ u, penalty u ∂C.haar) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have h1 : tilt C β m 0 (1 : Configuration g l → ℂ) = 1 :=
    div_self (num_one_ne (prior C l) (bulk_cont β m) (seam_cont m) 0)
  have h := avg_face C β hp (F := 1) continuous_const (fun _ _ _ => rfl)
  rw [one_mul,h1,one_mul] at h
  exact h.trans integral_complex_ofReal

/-- Every crossed plaquette gives zero normalized third cumulant at the decoupled
endpoint, even though its Haar mean may be nonzero. -/
theorem face_response_zero (C : WilsonFamily g) (β : ℝ) {m : Mask l} {p : Face l} (hp : p ∈ seams m)
    {F G : Configuration g l → ℂ} (cf : Continuous F) (cg : Continuous G)
    (af : Away m F) (ag : Away m G) : third (tilt C β m 0) F G (observable p) = 0 := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have h1 : tilt C β m 0 (1 : Configuration g l → ℂ) = 1 :=
    div_self (num_one_ne (prior C l) (bulk_cont β m) (seam_cont m) 0)
  have he := avg_face C β hp (F := 1) continuous_const (fun _ _ _ => rfl)
  rw [one_mul,h1,one_mul] at he
  unfold third
  rw [avg_face C β hp (cf.mul cg) (away_mul af ag),avg_face C β hp cf af,avg_face C β hp cg ag,he]
  ring

theorem zero_cut_derivative (C : WilsonFamily g) (β : ℝ) (m : Mask l)
    {F G : Configuration g l → ℂ} (cf : Continuous F) (cg : Continuous G) (af : Away m F) (ag : Away m G) :
    HasDerivAt (fun t => cov (tilt C β m t) F G) 0 (0:ℝ) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  refine (cov_deriv (prior C l) (bulk_cont β m) (seam_cont m) cf cg 0).congr_deriv ?_
  change -third (tilt C β m 0) F G (fun U => (seam m U:ℂ)) = 0
  rw [seam_sum C β m 0 cf cg, Finset.sum_eq_zero (fun p hp => face_response_zero C β hp cf cg af ag),neg_zero]

/-- Keeps the cancellation in the coupling integral for each individual plaquette. -/
theorem integrated_face_bound (C : WilsonFamily g) (β : ℝ) (m : Mask l)
    (F G : Configuration g l → ℂ) (hf : Supported F m true) (hg : Supported G m false)
    (cf : Continuous F) (cg : Continuous G) :
    ‖cov (fun H => ∫ U, H U ∂wilsonLaw g l β C.haar) F G‖ ≤
      ∑ p ∈ seams m, ‖∫ t in (0:ℝ)..β, third (tilt C β m t) F G (observable p)‖ := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have hc {H : Configuration g l → ℂ} (ch : Continuous H) : Continuous (fun t => tilt C β m t H) :=
    continuous_iff_continuousAt.mpr fun t => (avg_deriv (prior C l) (bulk_cont β m) (seam_cont m) ch t).continuousAt
  have hi (p : Face l) : Continuous (fun t => third (tilt C β m t) F G (observable p)) := by
    have cp : Continuous (observable (g := g) p) := Complex.continuous_ofReal.comp (cost_cont p)
    unfold third
    fun_prop (disch := first | apply hc; fun_prop | assumption)
  rw [connected_wilson_interpolation C β m F G hf hg cf cg, norm_neg,
    intervalIntegral.integral_finsetSum (fun p _ => (hi p).intervalIntegrable 0 β)]
  exact norm_sum_le _ _

end
end YangMillsCut
