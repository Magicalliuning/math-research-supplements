import YangMillsSurface

namespace YangMillsLeaf
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

abbrev loopAt (p : Face l) (U : Configuration g l) := plaquette U p.1 p.2.val.1 p.2.val.2

def foot (p : Face l) : Finset (Edge l) :=
  {(p.1,p.2.val.1), (p.1+Pi.single p.2.val.1 1,p.2.val.2),
   (p.1+Pi.single p.2.val.2 1,p.2.val.1), (p.1,p.2.val.2)}

def leg (p : Face l) (head : Bool) : Edge l :=
  (if head then p.1+Pi.single p.2.val.1 1 else p.1, p.2.val.2)

def Ignores {Y : Type*} (e : Edge l) (F : Configuration g l → Y) : Prop :=
  ∀ U V, (∀ j, j ≠ e → U j = V j) → F U = F V

theorem loop_ignores (p : Face l) {e : Edge l} (h : e ∉ foot p) :
    Ignores (g := g) e (loopAt p) := by
  intro U V hh
  have he (j : Edge l) (hj : j ∈ foot p) := hh j (fun eq => h (eq ▸ hj))
  unfold loopAt plaquette
  rw [he _ (by simp [foot]), he _ (by simp [foot]), he _ (by simp [foot]), he _ (by simp [foot])]

theorem leg_cut {m : Mask l} {p : Face l} (hp : p ∈ seams m) (b : Bool) : ¬intact m (leg p b) := by
  have hn : p.2.val.1 ≠ timeAxis := ne_of_lt (p.2.property.trans_le (Fin.le_last _))
  have hh (x : Site l) : (x+Pi.single p.2.val.1 1 : Site l) timeAxis = x timeAxis := by simp [Ne.symm hn]
  have hx := (Finset.mem_filter.mp hp).2
  cases b
  · exact hx
  · change m ((p.1 + Pi.single p.2.val.1 1 : Site l) timeAxis) ≠
        m ((p.1 + Pi.single p.2.val.1 1 + Pi.single p.2.val.2 1 : Site l) timeAxis)
    rw [add_right_comm p.1 (Pi.single p.2.val.1 1) (Pi.single p.2.val.2 1), hh, hh]
    exact hx

private def shiftLink (e : Edge l) (z : g.image) : Configuration g l ≃ᵐ Configuration g l :=
  MeasurableEquiv.piCongrRight fun j => MeasurableEquiv.mulLeft (if j=e then z else 1)

private theorem shift_preserves (C : WilsonFamily g) (e : Edge l) (z : g.image) :
    MeasurePreserving (shiftLink e z) (prior C l) (prior C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  exact measurePreserving_pi (α := fun _ : Edge l => g.image) (β := fun _ : Edge l => g.image)
    _ _ (fun j => measurePreserving_mul_left C.haar (if j=e then z else 1))

private theorem shift_apply (e j : Edge l) (z : g.image) (U : Configuration g l) :
    shiftLink e z U j = (if j=e then z else 1)*U j := rfl

private theorem shift_cont (e : Edge l) :
    Continuous (fun P : g.image × Configuration g l => shiftLink e P.1 P.2) := by
  apply continuous_pi
  intro j
  simp_rw [shift_apply]
  by_cases h : j=e
  · simp only [if_pos h]
    exact continuous_fst.mul ((continuous_apply j).comp continuous_snd)
  · simp only [if_neg h,one_mul]
    exact (continuous_apply j).comp continuous_snd

private theorem equivariant_row (C : WilsonFamily g) {m : Mask l} {p : Face l} (hp : p ∈ seams m)
    (b : Bool) (U : Configuration g l) (J : g.image → ℂ) (cj : Continuous J) :
    (∫ z, J (loopAt p (shiftLink (leg p b) (if b then z else z⁻¹) U)) ∂C.haar) = ∫ z, J z ∂C.haar := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := by
    constructor
    intro a
    let ν := C.haar.map (· * a)
    let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const a).aemeasurable
    change ν = C.haar
    simpa using (measure_eq_div_smul ν C.haar (s := univ) (by simp) (by simp))
  have hij := ne_of_lt p.2.property
  have hx : p.1 ≠ p.1+Pi.single p.2.val.1 1 := by
    intro he
    have hh := congrFun he p.2.val.1
    simp only [Pi.add_apply, Pi.single_eq_same] at hh
    have hz : (1 : ZMod l.val)=0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
    exact (Finset.mem_filter.mp hp).2 (by simp [topTime,bottom,hz])
  cases b
  · have tr (z : g.image) : loopAt p (shiftLink (leg p false) z⁻¹ U) = loopAt p U * z := by
      simp [leg, loopAt, plaquette, shift_apply, hij, Ne.symm hx, mul_assoc]
    simp only [Bool.false_eq_true,if_false,tr]
    have hh := measurePreserving_mul_left C.haar (loopAt p U)
    conv_rhs => rw [← hh.map_eq, integral_map hh.measurable.aemeasurable cj.aestronglyMeasurable]
  · let a := U (p.1,p.2.val.1)
    let b := U (leg p true)*((U (p.1+Pi.single p.2.val.2 1,p.2.val.1))⁻¹*(U (p.1,p.2.val.2))⁻¹)
    have tr (z : g.image) : loopAt p (shiftLink (leg p true) z U) = (a*z)*b := by
      simp [a,b,leg,loopAt,plaquette,shift_apply,hij,hx,mul_assoc]
    simp only [if_true,tr]
    have hh := (measurePreserving_mul_right C.haar b).comp (measurePreserving_mul_left C.haar a)
    conv_rhs => rw [← hh.map_eq, integral_map hh.measurable.aemeasurable cj.aestronglyMeasurable]
    rfl

/-- Integrating an exposed link removes its only plaquette even if the entire
remaining integrand depends on every other temporal and spatial link. -/
theorem leaf_integral (C : WilsonFamily g) {m : Mask l} {p : Face l} (hp : p ∈ seams m)
    (b : Bool) (F : Configuration g l → ℂ) (cf : Continuous F) (hf : Ignores (leg p b) F)
    (J : g.image → ℂ) (cj : Continuous J) :
    (∫ U, F U * J (loopAt p U) ∂prior C l) = (∫ U, F U ∂prior C l) * ∫ z, J z ∂C.haar := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let e := leg p b
  let s (z : g.image) := if b then z else z⁻¹
  have cs : Continuous s := by cases b <;> dsimp [s] <;> fun_prop
  have same (U : Configuration g l) (z : g.image) : F (shiftLink e z U) = F U :=
    hf _ _ (fun j hj => by simp [shift_apply,show j ≠ e from hj])
  have swap (z : g.image) : (∫ U, F U * J (loopAt p (shiftLink e (s z) U)) ∂prior C l) =
      ∫ U, F U*J (loopAt p U) ∂prior C l := by
    simpa only [same] using (shift_preserves C e (s z)).integral_comp' (fun U => F U*J (loopAt p U))
  have row (U : Configuration g l) : (∫ z, J (loopAt p (shiftLink e (s z) U)) ∂C.haar) = ∫ z, J z ∂C.haar :=
    equivariant_row C hp b U J cj
  have hsc := (shift_cont (g := g) e).comp ((cs.comp continuous_fst).prodMk continuous_snd)
  have hc : Continuous (fun Q : g.image × Configuration g l => F Q.2 * J (loopAt p (shiftLink e (s Q.1) Q.2))) :=
    (cf.comp continuous_snd).mul (cj.comp ((plaq_cont ..).comp hsc))
  have hi := hc.integrable_of_hasCompactSupport (μ := C.haar.prod (prior C l)) (isClosed_tsupport _).isCompact
  calc
    _ = ∫ z, ∫ U, F U * J (loopAt p (shiftLink e (s z) U)) ∂prior C l ∂C.haar := by simp_rw [swap]; simp
    _ = ∫ U, ∫ z, F U * J (loopAt p (shiftLink e (s z) U)) ∂C.haar ∂prior C l := integral_integral_swap hi
    _ = _ := by simp_rw [integral_const_mul, row]; rw [integral_mul_const]

end
end YangMillsLeaf
