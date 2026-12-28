import YangMillsResponse
import YangMillsCut
namespace YangMillsCut
open YangMillsResponse
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}
def bulk (β : ℝ) (m : Mask l) (U : Configuration g l) := -β*(side m true U + side m false U)
def tilt (C : WilsonFamily g) (β : ℝ) (m : Mask l) := avg (prior C l) (bulk (g := g) β m) (seam m)
def observable (p : Face l) (U : Configuration g l) : ℂ := cost U p

theorem bulk_cont (β : ℝ) (m : Mask l) : Continuous (bulk (g := g) β m) :=
  continuous_const.mul ((side_cont m true).add (side_cont m false))

private def sideWeight (β : ℝ) (m : Mask l) (b : Bool) (U : Configuration g l) : ℂ :=
  Real.exp (-β*side m b U)

private theorem sideWeight_cont (β : ℝ) (m : Mask l) (b : Bool) : Continuous (sideWeight (g := g) β m b) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (side_cont m b)))

private theorem sideWeight_support (β : ℝ) (m : Mask l) (b : Bool) : Supported (sideWeight (g := g) β m b) m b :=
  fun U V h => by unfold sideWeight; rw [side_agrees m b U V h]

private theorem cut_num (C : WilsonFamily g) (β : ℝ) (m : Mask l) (F G : Configuration g l → ℂ)
    (hf : Supported F m true) (hg : Supported G m false) (cf : Continuous F) (cg : Continuous G) :
    num (prior C l) (bulk β m) (seam m) 0 (F*G) =
      (∫ U, sideWeight β m true U*F U ∂prior C l) * ∫ U, sideWeight β m false U*G U ∂prior C l := by
  let L := sideWeight (g := g) β m true
  let R := sideWeight (g := g) β m false
  have hh := prior_independent C m (L*F) (R*G)
    (fun U V h => congrArg₂ (·*·) (sideWeight_support β m true U V h) (hf U V h))
    (fun U V h => congrArg₂ (·*·) (sideWeight_support β m false U V h) (hg U V h))
    ((sideWeight_cont ..).mul cf) ((sideWeight_cont ..).mul cg)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun U => ?_)) hh
  simp only [YangMillsResponse.weight,bulk,zero_mul,sub_zero,mul_add,Real.exp_add,Complex.ofReal_mul,
    L,R,sideWeight,Pi.mul_apply]
  ring

theorem cut_cov_zero (C : WilsonFamily g) (β : ℝ) (m : Mask l) (F G : Configuration g l → ℂ)
    (hf : Supported F m true) (hg : Supported G m false) (cf : Continuous F) (cg : Continuous G) :
    cov (tilt C β m 0) F G = 0 := by
  have h1 (b) : Supported (1 : Configuration g l → ℂ) m b := fun _ _ _ => rfl
  have hfg := cut_num C β m F G hf hg cf cg
  have hf1 := cut_num C β m F 1 hf (h1 false) cf continuous_const
  have h1g := cut_num C β m 1 G (h1 true) hg continuous_const cg
  have h11 := cut_num C β m 1 1 (h1 true) (h1 false) continuous_const continuous_const
  simp only [mul_one,one_mul,Pi.one_apply] at hf1 h1g h11
  unfold cov tilt avg
  rw [hfg,hf1,h1g,h11]
  rw [div_mul_div_comm]
  by_cases h : (∫ U, sideWeight β m true U ∂prior C l)*(∫ U, sideWeight β m false U ∂prior C l) = 0
  · simp [h]
  · field_simp
    ring

theorem physical_endpoint (C : WilsonFamily g) (β : ℝ) (m : Mask l) (F : Configuration g l → ℂ) :
    tilt C β m β F = ∫ U, F U ∂wilsonLaw g l β C.haar := by
  have hw (U : Configuration g l) : YangMillsResponse.weight (bulk β m) (seam m) β U = raw β U := by
    unfold YangMillsResponse.weight bulk raw
    rw [← partition_action m U]
    congr 1
    ring
  unfold tilt avg num
  simp_rw [hw]
  rw [wilson_complex]
  simp [part, integral_complex_ofReal]

private theorem tilt_add (C : WilsonFamily g) (β : ℝ) (m : Mask l) (t : ℝ) {F G : Configuration g l → ℂ}
    (cf : Continuous F) (cg : Continuous G) :
    tilt C β m t (F+G) = tilt C β m t F + tilt C β m t G := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  let w (x : Configuration g l) : ℂ := YangMillsResponse.weight (bulk β m) (seam m) t x
  have hw : Continuous w := Complex.continuous_ofReal.comp (weight_cont (bulk_cont β m) (seam_cont m) t)
  have hF : Integrable (fun x => w x*F x) (prior C l) := compact_int _ (hw.mul cf)
  have hG : Integrable (fun x => w x*G x) (prior C l) := compact_int _ (hw.mul cg)
  unfold tilt avg num
  simp only [Pi.add_apply,mul_add]
  rw [integral_add hF hG,add_div]

private theorem third_add (C : WilsonFamily g) (β : ℝ) (m : Mask l) (t : ℝ) {F G J K : Configuration g l → ℂ}
    (cf : Continuous F) (cg : Continuous G) (cj : Continuous J) (ck : Continuous K) :
    third (tilt C β m t) F G (J+K) = third (tilt C β m t) F G J + third (tilt C β m t) F G K := by
  unfold third
  simp only [mul_add,tilt_add C β m t ((cf.mul cg).mul cj) ((cf.mul cg).mul ck),
    tilt_add C β m t (cf.mul cj) (cf.mul ck),tilt_add C β m t (cg.mul cj) (cg.mul ck),tilt_add C β m t cj ck]
  ring

theorem seam_sum (C : WilsonFamily g) (β : ℝ) (m : Mask l) (t : ℝ) {F G : Configuration g l → ℂ}
    (cf : Continuous F) (cg : Continuous G) :
    third (tilt C β m t) F G (fun U => (seam m U:ℂ)) =
      ∑ p ∈ seams m, third (tilt C β m t) F G (observable p) := by
  have ho (p : Face l) : Continuous (observable (g := g) p) := Complex.continuous_ofReal.comp (cost_cont p)
  have h (s : Finset (Face l)) : third (tilt C β m t) F G (∑ p ∈ s, observable p) =
      ∑ p ∈ s, third (tilt C β m t) F G (observable p) := by
    induction s using Finset.induction_on with
    | empty => simp [third,tilt,avg,num]
    | @insert p s hp ih =>
      have hc : Continuous (∑ q ∈ s, observable (g := g) q) := by
        change Continuous (fun U => (∑ q ∈ s, observable (g := g) q) U)
        simp only [Finset.sum_apply]
        exact continuous_finsetSum _ fun q _ => ho q
      rw [Finset.sum_insert hp, Finset.sum_insert hp, third_add C β m t cf cg (ho p) hc, ih]
  convert h (seams m) using 2
  funext U
  simp [seam,observable]

/-- The exact connected finite Wilson observable equals the integral of the normalized
three-point response summed over the two time boundaries of a separating interval (or
over all boundaries of any separating Boolean mask). -/
theorem connected_wilson_interpolation (C : WilsonFamily g) (β : ℝ) (m : Mask l)
    (F G : Configuration g l → ℂ) (hf : Supported F m true) (hg : Supported G m false)
    (cf : Continuous F) (cg : Continuous G) :
    cov (fun H => ∫ U, H U ∂wilsonLaw g l β C.haar) F G =
      -(∫ t in (0:ℝ)..β, ∑ p ∈ seams m, third (tilt C β m t) F G (observable p)) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  have h := response_integral (prior C l) (bulk_cont β m) (seam_cont m) cf cg 0 β
  change cov (tilt C β m β) F G - cov (tilt C β m 0) F G = _ at h
  rw [cut_cov_zero C β m F G hf hg cf cg, sub_zero] at h
  simp_rw [← seam_sum C β m _ cf cg]
  rw [← show tilt C β m β = (fun H => ∫ U, H U ∂wilsonLaw g l β C.haar) from funext (physical_endpoint C β m)]
  exact h

end
end YangMillsCut
