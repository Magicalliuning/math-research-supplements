import FiberLift
import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Keep a coupling constraint on the first coordinates and prescribe
a different pair law in each row. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
namespace Wang

variable {I X Y : Type} [Fintype I]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [StandardBorelSpace Y] [Nonempty Y]

theorem joint_rows (π : I → Measure (X × Y)) [∀ i, IsProbabilityMeasure (π i)]
    {A : Set (I → X)} (h : Joint A (fun i => (π i).fst))
    (S : I → Set (X × Y)) (hs : ∀ i, ∀ᵐ p ∂π i, p ∈ S i)
    {C : Set (I → X × Y)} (hc : IsCompact C)
    (hsub : ∀ x ∈ A, ∀ y : I → Y, (∀ i, (x i,y i) ∈ S i) → (fun i => (x i,y i)) ∈ C) :
    Joint C π := by
  obtain ⟨ρ,hρ,ha,he⟩ := h
  change ∀ i, ρ.map (fun x => x i) = (π i).fst at he
  apply JointMoment.joint hc
  intro f
  let g (i : I) (x : X) := ∫ y, f i (x,y) ∂(π i).condKernel x
  have hi (i : I) : Integrable (g i) ((π i).fst) :=
    ((f i).integrable (π i)).integral_condKernel
  have hi' (i : I) : Integrable (fun x : I → X => g i (x i)) ρ := by
    have ht := hi i
    rw [← he i] at ht
    exact ht.comp_measurable (measurable_pi_apply i)
  have hg (i : I) : (∫ x, g i (x i) ∂ρ) = ∫ p, f i p ∂π i := by
    have ht := hi i
    rw [← he i] at ht
    rw [← integral_map (measurable_pi_apply i).aemeasurable ht.aestronglyMeasurable,he]
    exact Measure.integral_condKernel ((f i).integrable _)
  have hh (i : I) : ∀ᵐ x ∂ρ, ∀ᵐ y ∂(π i).condKernel (x i), (x i,y) ∈ S i := by
    apply ae_of_ae_map (f := fun p : I → X => p i) (p := fun x : X => ∀ᵐ y ∂(π i).condKernel x, (x,y) ∈ S i)
      (measurable_pi_apply i).aemeasurable
    rw [he]
    exact Measure.ae_ae_of_ae_compProd (p := fun p => p ∈ S i)
      (by rw [Measure.disintegrate]; exact hs i)
  have hi'' := integrable_finsetSum (s := Finset.univ)
    (f := fun i (x : I → X) => g i (x i)) (fun i _ => hi' i)
  obtain ⟨x,⟨hx,hx'⟩,hb⟩ := sample_le (ha.and (ae_all_iff.mpr hh)) hi''
  rw [integral_finsetSum _ (fun i _ => hi' i)] at hb
  simp only [hg] at hb
  have hchoice (i : I) : ∃ y, (x i,y) ∈ S i ∧ f i (x i,y) ≤ g i (x i) := by
    have hi : Integrable (fun y => f i (x i,y)) ((π i).condKernel (x i)) :=
      Integrable.of_bound ((f i).continuous.comp (continuous_const.prodMk continuous_id)
        ).aestronglyMeasurable ‖f i‖
          (Eventually.of_forall fun _ => (f i).norm_coe_le_norm _)
    exact sample_le (hx' i) hi
  choose y hy hle using hchoice
  exact ⟨_,hsub x hx y hy,(Finset.sum_le_sum fun i _ => hle i).trans hb⟩

end Wang
