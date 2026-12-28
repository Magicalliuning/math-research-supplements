import ConeBase
import Mathlib.MeasureTheory.Integral.Prod

/-!
A local-to-global lemma for support-constrained coupling.
Only the individual row maps must be measurable. The proof never chooses
a measurable family of conditional joint laws.
-/

noncomputable section
open MeasureTheory Set Filter
namespace Wang

variable {I X Y Ω : Type} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Y]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

def Joint (C : Set (I → X)) (ν : I → Measure X) : Prop :=
  ∃ π : Measure (I → X), IsProbabilityMeasure π ∧ (∀ᵐ x ∂π, x ∈ C) ∧
    ∀ i, π.map (fun x => x i) = ν i

lemma sample_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Ω → Prop} (h : ∀ᵐ t ∂μ, P t) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∃ t, P t ∧ g t ≤ ∫ u, g u ∂μ := by
  by_contra! hn
  let a := ∫ u, g u ∂μ
  have hp : ∀ᵐ t ∂μ, 0 < g t - a := h.mono fun t ht => sub_pos.mpr (hn t ht)
  have hz : ∫ t, (g t - a) ∂μ = 0 := by
    rw [integral_sub hg (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have he := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ ht => ht.le)
    (hg.sub (integrable_const a))).mp hz
  obtain ⟨t,ht,h0⟩ := (hp.and he).exists
  exact ht.ne h0.symm

omit [SecondCountableTopology X] in
lemma Joint.test {C : Set (I → X)} {ν : I → Measure X} (h : Joint C ν)
    (f : I → BoundedContinuousFunction X ℝ) :
    ∃ x ∈ C, ∑ i, f i (x i) ≤ ∑ i, ∫ y, f i y ∂ν i := by
  obtain ⟨π,hπ,hC,hm⟩ := h
  have hi (i : I) : Integrable (fun x : I → X => f i (x i)) π :=
    ((f i).integrable (π.map (fun x : I → X => x i))).comp_measurable (measurable_pi_apply i)
  have he (i : I) : (∫ y, f i y ∂ν i) = ∫ x, f i (x i) ∂π := by
    rw [← hm, integral_map (measurable_pi_apply i).aemeasurable
      (f i).continuous.aestronglyMeasurable]
  simp only [he, ← integral_finsetSum _ (fun i _ => hi i)]
  exact sample_le hC (integrable_finsetSum _ fun i _ => hi i)

/-- Integrate arbitrary couplings along a common parameter. Allowed supports
are compact but the parameter distribution need not have a density. -/
theorem fiber_lift {C : Set (I → X)} (hc : IsCompact C)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : I → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] (F : I → Ω × Y → X) (hm : ∀ i, Measurable (F i))
    (h : ∀ᵐ t ∂ρ, Joint C (fun i => (μ i).map (fun y => F i (t,y)))) :
    Joint C (fun i => (ρ.prod (μ i)).map (F i)) := by
  let hprob : ∀ i, IsProbabilityMeasure ((ρ.prod (μ i)).map (F i)) :=
    fun i => Measure.isProbabilityMeasure_map (hm i).aemeasurable
  apply JointMoment.joint hc
  intro f
  let g (i : I) (t : Ω) := ∫ y, f i (F i (t,y)) ∂μ i
  have hi (i : I) : Integrable (fun p => f i (F i p)) (ρ.prod (μ i)) :=
    ((f i).integrable ((ρ.prod (μ i)).map (F i))).comp_measurable (hm i)
  have hg (i : I) : Integrable (g i) ρ := (hi i).integral_prod_left
  have he (i : I) : (∫ x, f i x ∂(ρ.prod (μ i)).map (F i)) = ∫ t, g i t ∂ρ := by
    rw [integral_map (hm i).aemeasurable (f i).continuous.aestronglyMeasurable,
      integral_prod _ (hi i)]
  simp only [he, ← integral_finsetSum _ (fun i _ => hg i)]
  obtain ⟨t,ht,hb⟩ := sample_le h (integrable_finsetSum _ fun i _ => hg i)
  obtain ⟨x,hx,hl⟩ := ht.test f
  refine ⟨x,hx,hl.trans (le_trans (le_of_eq ?_) hb)⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_map ((hm i).comp (measurable_const.prodMk measurable_id)).aemeasurable
    (f i).continuous.aestronglyMeasurable

/-- Version with distinct parameter marginals. Coupling the parameters
first only has to make the row-wise subproblem feasible almost surely. -/
theorem joint_fibers {C : Set (I → X)} (hc : IsCompact C)
    (ρ : Measure (I → Ω)) [IsProbabilityMeasure ρ] (η : I → Measure Ω)
    (hr : ∀ i, ρ.map (fun t => t i) = η i)
    (μ : I → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    (F : I → Ω × Y → X) (hm : ∀ i, Measurable (F i))
    (h : ∀ᵐ t ∂ρ, Joint C (fun i => (μ i).map (fun y => F i (t i,y)))) :
    Joint C (fun i => ((η i).prod (μ i)).map (F i)) := by
  let G (i : I) : (I → Ω) × Y → Ω × Y := Prod.map (fun t => t i) id
  have hG (i : I) : Measurable (G i) := (measurable_pi_apply i).prodMap measurable_id
  have hmap (i : I) : (ρ.prod (μ i)).map (F i ∘ G i) =
      ((η i).prod (μ i)).map (F i) := by
    rw [← Measure.map_map (hm i) (hG i)]
    unfold G
    rw [← Measure.map_prod_map ρ (μ i) (measurable_pi_apply i) measurable_id,
        Measure.map_id, hr]
  simp_rw [← hmap]
  exact fiber_lift hc ρ μ (fun i => F i ∘ G i) (fun i => (hm i).comp (hG i)) h

end Wang
