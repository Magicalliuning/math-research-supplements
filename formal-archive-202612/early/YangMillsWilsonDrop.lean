import YangMillsGibbs

/-! A Wilson-law bound for a noncentral deformation selected using frozen links. -/
namespace YangMillsWilsonDrop
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette MeasureTheory Set
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

abbrev Frozen (s : Finset (Edge l)) := {e : Edge l // e ∈ s} → g.image
abbrev Moving (s : Finset (Edge l)) := {e : Edge l // e ∉ s} → g.image

/-- The multiplier on a moving edge may inspect every frozen link. -/
def shear (s : Finset (Edge l)) (m : Frozen (g := g) s → Moving (g := g) s) :
    Configuration g l → Configuration g l := by
  classical
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge l => g.image) (· ∈ s)
  exact fun U => split.symm ((split U).1, m (split U).1 * (split U).2)

theorem shear_preserves (C : WilsonFamily g) (s : Finset (Edge l))
    (m : Frozen (g := g) s → Moving (g := g) s) (hm : Measurable m) :
    MeasurePreserving (shear s m) (prior C l) (prior C l) := by
  classical
  let : IsProbabilityMeasure C.haar := C.probability
  let : C.haar.IsHaarMeasure := C.invariantHaar
  let a := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge l => g.image) (· ∈ s)
  let μ := Measure.pi fun _ : {e : Edge l // e ∈ s} => C.haar
  let ν := Measure.pi fun _ : {e : Edge l // e ∉ s} => C.haar
  have ha : MeasurePreserving a (prior C l) (μ.prod ν) := by
    unfold a prior μ ν
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Edge l => C.haar) (· ∈ s) using 2
    congr 3
    apply Subsingleton.elim
  have hleft (x : Frozen s) : MeasurePreserving (fun y : Moving s => m x * y) ν ν :=
    measurePreserving_pi (α := fun _ : {e : Edge l // e ∉ s} => g.image)
      (β := fun _ : {e : Edge l // e ∉ s} => g.image) _ _
      (fun e => measurePreserving_mul_left C.haar (m x e))
  have hskew := (MeasurePreserving.id μ).skew_product
    (g := fun (x : Frozen s) (y : Moving s) => m x * y)
    ((hm.comp measurable_fst).mul measurable_snd)
    (Filter.Eventually.of_forall fun x => (hleft x).map_eq)
  exact ha.symm.comp (hskew.comp ha)

theorem gain_tail (C : WilsonFamily g) (Φ : Configuration g l → Configuration g l)
    (hΦ : MeasurePreserving Φ (prior C l) (prior C l)) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ)
    (B : Configuration g l → ℝ) (hc : Continuous B) (hb : ∀ U, 0 ≤ B U)
    (hinv : ∀ U, B (Φ U) = B U) :
    (∫ U, if h ≤ wilsonEnergy U - wilsonEnergy (Φ U) then B U else 0
      ∂wilsonLaw g l β C.haar) ≤ Real.exp (-β*h) * ∫ U, B U ∂wilsonLaw g l β C.haar := by
  let ν := prior C l
  let F := fun U : Configuration g l => raw β U * B U
  have hf : Continuous F := (Real.continuous_exp.comp (continuous_const.mul energy_cont)).mul hc
  have hi : Integrable F ν := prior_int C hf
  have hmap : (∫ U, F (Φ U) ∂ν) = ∫ U, F U ∂ν := by
    have h' := integral_map (μ := ν) hΦ.measurable.aemeasurable
      (hf.aestronglyMeasurable (μ := ν.map Φ))
    rw [hΦ.map_eq] at h'
    exact h'.symm
  rw [gibbs_integral, gibbs_integral, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (part_pos C l β).le
  change _ ≤ Real.exp (-β*h) * ∫ U, F U ∂ν
  rw [← hmap, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · refine Filter.Eventually.of_forall fun U => mul_nonneg (Real.exp_pos _).le ?_
    split <;> first | exact hb U | exact le_rfl
  · exact (hΦ.integrable_comp_of_integrable hi).const_mul _
  · refine Filter.Eventually.of_forall fun U => ?_
    dsimp only [F]
    rw [hinv]
    split_ifs with H
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hb U)
      unfold raw
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left H hβ]
    · simp only [mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hb U))

theorem shear_gain_tail (C : WilsonFamily g) (s : Finset (Edge l))
    (m : Frozen (g := g) s → Moving (g := g) s) (hm : Measurable m)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    (∫ U, if h ≤ wilsonEnergy U - wilsonEnergy (shear s m U) then (1:ℝ) else 0
      ∂wilsonLaw g l β C.haar) ≤ Real.exp (-β*h) := by
  let : IsProbabilityMeasure (wilsonLaw g l β C.haar) := law_probability C hβ
  simpa using gain_tail C (shear s m) (shear_preserves C s m hm) hβ h
    (fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ => rfl)

end
end YangMillsWilsonDrop
