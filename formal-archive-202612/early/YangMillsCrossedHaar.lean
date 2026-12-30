import YangMillsGibbs

namespace YangMillsPlaquette
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica MeasureTheory Set Filter
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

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

private def gauge (a : Site l → g.image) : Configuration g l ≃ᵐ Configuration g l :=
  MeasurableEquiv.piCongrRight fun e : Edge l => (MeasurableEquiv.mulLeft (a e.1)).trans
    (MeasurableEquiv.mulRight (a (e.1+Pi.single e.2 1))⁻¹)

private theorem gauge_face (a : Site l → g.image) (U : Configuration g l) (x : Site l) (i j : Axis) :
    plaquette (gauge a U) x i j = a x * plaquette U x i j * (a x)⁻¹ := by
  change plaquette (fun e => a e.1 * U e * (a (e.1+Pi.single e.2 1))⁻¹) x i j = _
  unfold plaquette
  dsimp only
  rw [add_right_comm x (Pi.single i 1) (Pi.single j 1)]
  simp [mul_assoc]

private theorem gauge_cost (a : Site l → g.image) (U : Configuration g l) (p : Face l) :
    cost (gauge a U) p = cost U p := by
  unfold cost
  rw [gauge_face]
  let b := a p.1
  let v := plaquette U p.1 p.2.val.1 p.2.val.2
  have h : (b * v * b⁻¹).val.val.trace = v.val.val.trace := by
    change (b.val.val * v.val.val * (b⁻¹).val.val).trace = _
    rw [Matrix.trace_mul_cycle]
    have hi : (b⁻¹).val.val * b.val.val = 1 :=
      congrArg (fun u : g.image => u.val.val) (inv_mul_cancel b)
    rw [hi, one_mul]
  rw [h]

private theorem gauge_law (C : WilsonFamily g) (β : ℝ) (a : Site l → g.image) :
    MeasurePreserving (gauge a) (wilsonLaw g l β C.haar) (wilsonLaw g l β C.haar) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := right_haar C
  apply law_preserving
  · exact measurePreserving_pi (α := fun _ : Edge l => g.image) (β := fun _ : Edge l => g.image) _ _
      (fun e => (measurePreserving_mul_right C.haar (a (e.1+Pi.single e.2 1))⁻¹).comp
        (measurePreserving_mul_left C.haar (a e.1)))
  · intro U
    exact Finset.sum_congr rfl fun p _ => gauge_cost a U p

/-- An inverse link at distinct endpoints is exactly Haar in the interacting
periodic Gibbs ensemble. The rest of that same configuration is integrated out. -/
theorem inverse_link_haar (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (e : Edge l)
    (hne : e.1 ≠ e.1 + Pi.single e.2 1) :
    MeasurePreserving (fun U : Configuration g l => (U e)⁻¹) (wilsonLaw g l β C.haar) C.haar := by
  classical
  let μ := wilsonLaw g l β C.haar
  let f (U : Configuration g l) := (U e)⁻¹
  have hf : Measurable f := (measurable_pi_apply e).inv
  let ν := μ.map f
  let : IsProbabilityMeasure μ := law_probability C hβ
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : ν.IsMulLeftInvariant := by
    constructor
    intro z
    let a (x : Site l) := if x = e.1 + Pi.single e.2 1 then z else 1
    have he (U) : f (gauge a U) = z * f U := by
      change (a e.1 * U e * (a (e.1 + Pi.single e.2 1))⁻¹)⁻¹ = z * (U e)⁻¹
      simp [a, hne]
    change (μ.map f).map (z * ·) = μ.map f
    rw [Measure.map_map (measurable_const_mul z) hf]
    have hh : (z * ·) ∘ f = f ∘ gauge a := funext fun U => (he U).symm
    rw [hh, ← Measure.map_map hf (gauge a).measurable, (gauge_law C β a).map_eq]
  refine ⟨hf, ?_⟩
  change ν = C.haar
  simpa using (measure_eq_div_smul ν C.haar (s := univ) (by simp) (by simp))

private def mixedLoop (U V : Configuration g l) (p : Face l) : g.image :=
  let x := p.1
  let i := p.2.val.1
  let j := p.2.val.2
  U (x,i) * (U (x+Pi.single i 1,j) * ((V (x+Pi.single j 1,i))⁻¹ * (U (x,j))⁻¹))

private theorem end_ne (p : Face l) (m : Mask l) (hm : m (bottom p) ≠ m (topTime p)) :
    p.1+Pi.single p.2.val.2 1 ≠ (p.1+Pi.single p.2.val.2 1 : Site l)+Pi.single p.2.val.1 1 := by
  intro he
  have hz : (1 : ZMod l.val) = 0 := by
    have h := congrFun he p.2.val.1
    simp only [Pi.add_apply, Pi.single_eq_same] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  apply hm
  simp [bottom, topTime, hz]

theorem crossed_haar_test (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (m : Mask l) (p : Face l)
    (hm : m (bottom p) ≠ m (topTime p)) (F : g.image → ℝ) (hc : Continuous F)
    (hb : ∀ u, |F u| ≤ 1) :
    (∫ P, F (plaquette (exchange m P).1 p.1 p.2.val.1 p.2.val.2) ∂law₂ C l β) =
      ∫ u, F u ∂C.haar := by
  let μ := wilsonLaw g l β C.haar
  let : IsProbabilityMeasure μ := law_probability C hβ
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let : C.haar.IsMulRightInvariant := right_haar C
  let e : Edge l := (p.1+Pi.single p.2.val.2 1,p.2.val.1)
  have hlink := inverse_link_haar C hβ e (end_ne p m hm)
  have fixed (U : Configuration g l) :
      (∫ V, F (mixedLoop U V p) ∂μ) = ∫ u, F u ∂C.haar := by
    let a := U (p.1,p.2.val.1) * U (p.1+Pi.single p.2.val.1 1,p.2.val.2)
    let b := (U (p.1,p.2.val.2))⁻¹
    have hp := (measurePreserving_mul_right C.haar b).comp ((measurePreserving_mul_left C.haar a).comp hlink)
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
    congr 1
    funext V
    simp only [Function.comp_apply, mixedLoop, a, b, e, mul_assoc]
  let H (P : Pair g l) := F (mixedLoop P.1 P.2 p)
  have hi : Integrable H (μ.prod μ) := by
    have hcont : Continuous (fun P : Pair g l => mixedLoop P.1 P.2 p) := by
      unfold mixedLoop
      fun_prop
    apply (integrable_const 1).mono' (hc.comp hcont).aestronglyMeasurable
    exact Eventually.of_forall fun P => hb _
  have hH : (∫ P, H P ∂μ.prod μ) = ∫ u, F u ∂C.haar := by
    rw [integral_prod _ hi]
    change (∫ U, ∫ V, F (mixedLoop U V p) ∂μ ∂μ) = _
    simp_rw [fixed]
    simp
  have h₀ : (p.1+Pi.single p.2.val.1 1 : Site l) timeAxis = bottom p := by
    have hn : p.2.val.1 ≠ timeAxis := ne_of_lt (p.2.property.trans_le (Fin.le_last _))
    simp [bottom, Ne.symm hn]
  have he (P : Pair g l) : plaquette (exchange m P).1 p.1 p.2.val.1 p.2.val.2 =
      mixedLoop (pick P (m (bottom p))) (pick P (m (topTime p))) p := by
    unfold plaquette exchange mixedLoop bottom topTime
    dsimp only
    rw [show (p.1 + Pi.single p.2.val.1 1 : Site l) timeAxis = p.1 timeAxis from h₀]
  simp_rw [he]
  cases h : m (bottom p) <;> cases k : m (topTime p) <;> simp_all only [pick, Bool.false_eq_true,
    ↓reduceIte, Bool.true_eq_false, not_true_eq_false, ne_eq]
  all_goals first | exact hH | exact (MeasurePreserving.integral_comp' (f := MeasurableEquiv.prodComm) (Measure.measurePreserving_swap (μ := μ) (ν := μ)) H).trans hH

end
end YangMillsPlaquette
