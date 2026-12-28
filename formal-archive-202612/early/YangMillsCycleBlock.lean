import YangMillsCycleGeometry
import YangMillsWilsonConditional
namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsWilsonConditional YangMillsLinkDensity YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse
open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def put (s : List (Edge l)) (U Z : Configuration g l) (j : Edge l) := if j ∈ s then Z j else U j
def separated (e j : Edge l) := e ≠ j ∧ Disjoint (neighborhood e) (neighborhood j)

private theorem put_cons (e : Edge l) (s : List (Edge l)) (U Z : Configuration g l) :
    put (e::s) U Z = Function.update (put s U Z) e (Z e) := by
  funext j
  by_cases h : j=e
  · simp [put,h]
  · simp [put,h]

private theorem put_nil (U Z : Configuration g l) : put [] U Z = U := funext fun j => by simp [put]

def increment (U : Configuration g l) (e : Edge l) (x : g.image) := actionOnLink U e x - wilsonEnergy U

private theorem freeze_base (U : Configuration g l) (e : Edge l) : actionOnLink U e (U e) = wilsonEnergy U := by
  simp [actionOnLink]

private theorem frozen_increment (s : List (Edge l)) (U Z : Configuration g l) (e : Edge l)
    (hsep : ∀ j ∈ s, separated e j) (x : g.image) : increment (put s U Z) e x = increment U e x := by
  induction s with
  | nil => rw [put_nil]
  | cons j js ih =>
    have hj := hsep j (by simp)
    let V := put js U Z
    let B := Function.update V j (Z j)
    have ha := distant_action_diff B V e j hj.2 (fun k hk => Function.update_of_ne hk ..) x (V e)
    have hb : B e = V e := Function.update_of_ne hj.1 ..
    rw [← hb,freeze_base, hb,freeze_base] at ha
    rw [put_cons]
    exact ha.trans (ih (fun k hk => hsep k (by simp [hk])))

/-- Disjoint plaquette neighborhoods make all mixed terms vanish identically,
before any integration and without any restriction on the exterior links. -/
theorem block_energy (s : List (Edge l)) (hs : s.Pairwise separated) (U Z : Configuration g l) :
    wilsonEnergy (put s U Z) = wilsonEnergy U + (s.map fun e => increment U e (Z e)).sum := by
  induction s with
  | nil => rw [put_nil]; simp
  | cons e es ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hs
    have h := frozen_increment es U Z e hf (Z e)
    unfold increment actionOnLink at h
    rw [put_cons,List.map_cons,List.sum_cons]
    rw [ih ht] at h
    change _ = wilsonEnergy U + ((wilsonEnergy (Function.update U e (Z e)) - wilsonEnergy U) + _)
    linarith

def rawFactor (β : ℝ) (U : Configuration g l) (e : Edge l) (z : g.image) :=
  Real.exp (-β * increment U e z)

theorem block_weight (s : List (Edge l)) (hs : s.Pairwise separated) (β : ℝ) (U Z : Configuration g l) :
    raw β (put s U Z) = raw β U * (s.map fun e => rawFactor β U e (Z e)).prod := by
  have h (t : List (Edge l)) : Real.exp (-β*(t.map fun e => increment U e (Z e)).sum) =
      (t.map fun e => rawFactor β U e (Z e)).prod := by
    induction t with
    | nil => simp
    | cons e es ih => simp only [List.map_cons,List.sum_cons,List.prod_cons,mul_add,Real.exp_add,ih,rawFactor]
  unfold raw
  rw [block_energy s hs,mul_add,Real.exp_add,h]

theorem rawFactor_density (C : WilsonFamily g) (β : ℝ) (U : Configuration g l) (e : Edge l) (z : g.image) :
    rawFactor β U e z / (∫ x, rawFactor β U e x ∂C.haar) = density C.haar (logWeight U e β) z := by
  have h (x : g.image) : rawFactor β U e x = Real.exp (β*wilsonEnergy U)*Real.exp (logWeight U e β x) := by
    unfold rawFactor increment logWeight
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_const_mul,mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  rfl

private def swapRows (s : List (Edge l)) : Pair g l ≃ᵐ Pair g l :=
  let a := MeasurableEquiv.arrowProdEquivProdArrow g.image g.image (Edge l)
  let f (e : Edge l) : g.image × g.image ≃ᵐ g.image × g.image :=
    if e ∈ s then MeasurableEquiv.prodComm else MeasurableEquiv.refl _
  a.symm.trans ((MeasurableEquiv.piCongrRight f).trans a)

private theorem swap_first (s : List (Edge l)) (P : Pair g l) : (swapRows s P).1 = put s P.1 P.2 := by
  funext e
  change ((if e ∈ s then MeasurableEquiv.prodComm else MeasurableEquiv.refl _) (P.1 e,P.2 e)).1 = _
  by_cases h : e ∈ s
  · rw [if_pos h,put,if_pos h]; rfl
  · rw [if_neg h,put,if_neg h]; rfl

private theorem swap_law (C : WilsonFamily g) (s : List (Edge l)) :
    MeasurePreserving (swapRows s) ((prior C l).prod (prior C l)) ((prior C l).prod (prior C l)) := by
  let : IsProbabilityMeasure C.haar := C.probability
  have ha := measurePreserving_arrowProdEquivProdArrow g.image g.image (Edge l) (fun _ => C.haar) (fun _ => C.haar)
  let f (e : Edge l) : g.image × g.image ≃ᵐ g.image × g.image :=
    if e ∈ s then MeasurableEquiv.prodComm else MeasurableEquiv.refl _
  have hf (e : Edge l) : MeasurePreserving (f e) (C.haar.prod C.haar) (C.haar.prod C.haar) := by
    dsimp only [f]
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  exact ha.comp ((measurePreserving_pi (α := fun _ : Edge l => g.image × g.image)
    (β := fun _ : Edge l => g.image × g.image) _ _ hf).comp ha.symm)

private theorem put_cont (s : List (Edge l)) :
    Continuous (fun P : Pair g l => put s P.1 P.2) := by
  apply continuous_pi
  intro e
  by_cases h : e ∈ s <;> simp [put,h] <;> fun_prop

theorem prior_resample {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (C : WilsonFamily g) (s : List (Edge l)) (F : Configuration g l → B) (cF : Continuous F) :
    (∫ U, ∫ Z, F (put s U Z) ∂prior C l ∂prior C l) = ∫ U, F U ∂prior C l := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have hi := (cF.comp (put_cont s)).integrable_of_hasCompactSupport (μ := (prior C l).prod (prior C l))
    (isClosed_tsupport _).isCompact
  have h := (swap_law C s).integral_comp' (fun P => F P.1)
  simp only [swap_first] at h
  change Integrable (fun P : Pair g l => F (put s P.1 P.2)) _ at hi
  rw [← integral_prod (fun P : Pair g l => F (put s P.1 P.2)) hi]
  simpa [integral_fun_fst] using h

/-- A uniform bound on the unnormalized conditional rows transfers to the
actual normalized Wilson expectation, without a further spatial-volume factor. -/
theorem wilson_of_block_rows (C : WilsonFamily g) (s : List (Edge l)) (β : ℝ)
    (F : Configuration g l → ℝ) (cF : Continuous F) (b : ℝ)
    (rows : ∀ U : Configuration g l, (∫ Z, raw β (put s U Z)*F (put s U Z) ∂prior C l) ≤
      b * ∫ Z, raw β (put s U Z) ∂prior C l) :
    (∫ U, F U ∂wilsonLaw g l β C.haar) ≤ b := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have cR : Continuous (raw (g := g) (l := l) β) := Real.continuous_exp.comp (continuous_const.mul energy_cont)
  have intl {L : Configuration g l → ℝ} (cL : Continuous L) :
      Integrable (fun U => ∫ Z, L (put s U Z) ∂prior C l) (prior C l) :=
    ((cL.comp (put_cont s)).integrable_of_hasCompactSupport (μ := (prior C l).prod (prior C l))
      (isClosed_tsupport _).isCompact).integral_prod_left
  have h := integral_mono (intl (cR.mul cF)) ((intl cR).const_mul b) rows
  change (∫ U, ∫ Z, (fun A => raw β A*F A) (put s U Z) ∂prior C l ∂prior C l) ≤
    ∫ U, b*(∫ Z, raw β (put s U Z) ∂prior C l) ∂prior C l at h
  rw [prior_resample C s (fun A => raw β A * F A) (cR.mul cF),integral_const_mul,prior_resample C s _ cR] at h
  rw [gibbs_integral C β F]
  exact (div_le_iff₀ (part_pos C l β)).mpr h

end
end YangMillsCycle
