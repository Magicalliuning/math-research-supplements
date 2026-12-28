import YangMillsCut
namespace YangMillsCut
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def intact (m : Mask l) (e : Edge l) : Prop :=
  m (e.1 timeAxis) = m ((e.1 + Pi.single e.2 1 : Site l) timeAxis)

def Away {Y : Type*} (m : Mask l) (F : Configuration g l → Y) : Prop :=
  ∀ U V, (∀ e, intact m e → U e = V e) → F U = F V

/-- A single fixed stencil on either side of the time cut suffices for a genuine field insertion. -/
theorem insertion_away (C : WilsonFamily g) (W : WilsonRegularity C) (v : C.Token) :
    ∃ K : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)) (m : Mask _)
      (b : Bool), (∀ q ∈ K, m ((q timeAxis : ZMod (C.period p * C.denominator N).val)+x timeAxis) = b) →
      Away m (C.insertion N p v x) := by
  classical
  obtain ⟨K,hK⟩ := W.localSupport v
  refine ⟨K, ?_⟩
  intro N p x m b hb U V he
  apply hK
  intro e hs ht
  apply he e
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hs
  obtain ⟨c,hc,ec⟩ := Finset.mem_image.mp ht
  change m (e.1 timeAxis) = m ((e.1+Pi.single e.2 1 : Site _) timeAxis)
  rw [← ec, ← ea]
  exact (hb a ha).trans (hb c hc).symm

theorem away_mul {F G : Configuration g l → ℂ} {m : Mask l} (hf : Away m F) (hg : Away m G) :
    Away m (F*G) := fun U V h => congrArg₂ (·*·) (hf U V h) (hg U V h)

theorem away_side (m : Mask l) (b : Bool) : Away m (side (g := g) m b) := by
  intro U V he
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : m (bottom p) = b ∧ m (topTime p) = b
  · simp only [if_pos h]
    let x := p.1
    let i := p.2.val.1
    let j := p.2.val.2
    have hn : i ≠ timeAxis := ne_of_lt (p.2.property.trans_le (Fin.le_last _))
    have hs (y : Site l) : (y+Pi.single i 1 : Site l) timeAxis = y timeAxis := by simp [Ne.symm hn]
    have heq : m (x timeAxis) = m ((x+Pi.single j 1 : Site l) timeAxis) := h.1.trans h.2.symm
    have h1 := he (x,i) (by unfold intact; dsimp only; rw [hs])
    have h2 := he (x+Pi.single i 1,j) (by
      unfold intact
      dsimp only
      rw [add_right_comm x (Pi.single i 1) (Pi.single j 1), hs, hs]
      exact heq)
    have h3 := he (x+Pi.single j 1,i) (by unfold intact; dsimp only; rw [hs])
    have h4 := he (x,j) heq
    change penalty (plaquette U x i j) = penalty (plaquette V x i j)
    simp only [plaquette,h1,h2,h3,h4]
  · simp only [if_neg h]

private instance imageSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private theorem right_haar (C : WilsonFamily g) : C.haar.IsMulRightInvariant := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  constructor
  intro a
  let ν := C.haar.map (· * a)
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const a).aemeasurable
  change ν = C.haar
  simpa using (measure_eq_div_smul ν C.haar (s := univ) (by simp) (by simp))


private def twist (e : Edge l) (z : g.image) : Configuration g l ≃ᵐ Configuration g l :=
  MeasurableEquiv.piCongrRight fun j : Edge l => MeasurableEquiv.mulLeft (if j=e then z else 1)

private theorem twist_preserves (C : WilsonFamily g) (e : Edge l) (z : g.image) :
    MeasurePreserving (twist e z) (prior C l) (prior C l) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  exact measurePreserving_pi (α := fun _ : Edge l => g.image) (β := fun _ : Edge l => g.image)
    _ _ (fun j => measurePreserving_mul_left C.haar (if j=e then z else 1))

private theorem twist_apply (e j : Edge l) (z : g.image) (U : Configuration g l) :
    twist e z U j = (if j=e then z else 1)*U j := rfl

private theorem twist_cont (e : Edge l) :
    Continuous (fun P : g.image × Configuration g l => twist e P.1 P.2) := by
  apply continuous_pi
  intro j
  simp_rw [twist_apply]
  by_cases h : j=e
  · simp only [if_pos h]
    exact continuous_fst.mul ((continuous_apply j).comp continuous_snd)
  · simp only [if_neg h,one_mul]
    exact (continuous_apply j).comp continuous_snd

private def moving (p : Face l) : Edge l := (p.1+Pi.single p.2.val.1 1,p.2.val.2)

private theorem moving_cut {m : Mask l} {p : Face l} (h : p ∈ seams m) : ¬intact m (moving p) := by
  have hn : p.2.val.1 ≠ timeAxis := ne_of_lt (p.2.property.trans_le (Fin.le_last _))
  have hh (x : Site l) : (x+Pi.single p.2.val.1 1 : Site l) timeAxis = x timeAxis := by simp [Ne.symm hn]
  unfold moving intact
  dsimp only
  rw [add_right_comm p.1 (Pi.single p.2.val.1 1) (Pi.single p.2.val.2 1), hh, hh]
  exact (Finset.mem_filter.mp h).2

private theorem base_distinct {m : Mask l} {p : Face l} (h : p ∈ seams m) :
    p.1 ≠ p.1+Pi.single p.2.val.1 1 := by
  intro he
  have hh := congrFun he p.2.val.1
  simp only [Pi.add_apply, Pi.single_eq_same] at hh
  have hz : (1 : ZMod l.val)=0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
  exact (Finset.mem_filter.mp h).2 (by simp [topTime,bottom,hz])

private theorem changed_loop {m : Mask l} {p : Face l} (hp : p ∈ seams m) (U : Configuration g l) (z : g.image) :
    plaquette (twist (moving p) z U) p.1 p.2.val.1 p.2.val.2 =
      U (p.1,p.2.val.1)*z*(U (moving p)*((U (p.1+Pi.single p.2.val.2 1,p.2.val.1))⁻¹*(U (p.1,p.2.val.2))⁻¹)) := by
  have hj := ne_of_lt p.2.property
  have h1 : (p.1,p.2.val.1) ≠ moving p := fun eq => hj (congrArg Prod.snd eq)
  have h3 : (p.1+Pi.single p.2.val.2 1,p.2.val.1) ≠ moving p := fun eq => hj (congrArg Prod.snd eq)
  have h4 : (p.1,p.2.val.2) ≠ moving p := fun eq => base_distinct hp (congrArg Prod.fst eq)
  unfold plaquette
  rw [show (p.1+Pi.single p.2.val.1 1,p.2.val.2) = moving p from rfl]
  simp [twist_apply,h1,h3,h4,mul_assoc]

/-- Under the product prior a crossed face has its Haar law even after testing against
an arbitrary continuous function of the uncut links. -/
theorem free_face_test (C : WilsonFamily g) {m : Mask l} {p : Face l} (hp : p ∈ seams m)
    (F : Configuration g l → ℂ) (cf : Continuous F) (af : Away m F) (J : g.image → ℂ) (cj : Continuous J) :
    (∫ U, F U*J (plaquette U p.1 p.2.val.1 p.2.val.2) ∂prior C l) =
      (∫ U, F U ∂prior C l)*(∫ z, J z ∂C.haar) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := right_haar C
  let P (U : Configuration g l) := plaquette U p.1 p.2.val.1 p.2.val.2
  let e := moving p
  have inv (U : Configuration g l) (z : g.image) : F (twist e z U) = F U := by
    apply af
    intro j hj
    have hn : j ≠ e := fun he => moving_cut hp (show intact m e by rwa [← he])
    simp [twist_apply,hn]
  have swap (z : g.image) : (∫ U, F U*J (P (twist e z U)) ∂prior C l) = ∫ U, F U*J (P U) ∂prior C l := by
    have hh := (twist_preserves C e z).integral_comp' (fun U => F U*J (P U))
    simpa only [inv] using hh
  have row (U : Configuration g l) : (∫ z, J (P (twist e z U)) ∂C.haar) = ∫ z, J z ∂C.haar := by
    let a := U (p.1,p.2.val.1)
    let b := U (moving p)*((U (p.1+Pi.single p.2.val.2 1,p.2.val.1))⁻¹*(U (p.1,p.2.val.2))⁻¹)
    have hh := (measurePreserving_mul_right C.haar b).comp (measurePreserving_mul_left C.haar a)
    conv_rhs => rw [← hh.map_eq, integral_map hh.measurable.aemeasurable cj.aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => congrArg J (changed_loop hp U z)
  have hc : Continuous (fun q : g.image × Configuration g l => F q.2*J (P (twist e q.1 q.2))) :=
    (cf.comp continuous_snd).mul (cj.comp ((plaq_cont ..).comp (twist_cont e)))
  have hi := hc.integrable_of_hasCompactSupport (μ := C.haar.prod (prior C l)) (isClosed_tsupport _).isCompact
  calc
    _ = ∫ z, ∫ U, F U*J (P (twist e z U)) ∂prior C l ∂C.haar := by simp_rw [swap]; simp [P]
    _ = ∫ U, ∫ z, F U*J (P (twist e z U)) ∂C.haar ∂prior C l := integral_integral_swap hi
    _ = _ := by simp_rw [integral_const_mul, row]; rw [integral_mul_const]

end
end YangMillsCut
