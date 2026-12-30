import CompactMoments

/-! Support-constrained couplings with different marginals. -/
noncomputable section
open MeasureTheory Set
namespace JointMoment

variable {I X : Type} [Fintype I] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem joint {K : Set (I → X)} (hc : IsCompact K) (ν : I → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ f : I → BoundedContinuousFunction X ℝ, ∃ x ∈ K,
      ∑ i, f i (x i) ≤ ∑ i, ∫ y, f i y ∂ν i) :
    ∃ μ : Measure (I → X), IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ K) ∧
      ∀ i, μ.map (fun x => x i) = ν i := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let T (f : I → BoundedContinuousFunction X ℝ) : BoundedContinuousFunction K ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K => ∑ i, f i (x.val i), continuous_finsetSum _ fun i _ =>
        (f i).continuous.comp ((continuous_apply i).comp continuous_subtype_val)⟩
  let b (f : I → BoundedContinuousFunction X ℝ) := ∑ i, ∫ y, f i y ∂ν i
  have ht (S : Finset (I → BoundedContinuousFunction X ℝ)) (a : ↥S → ℝ) :
      ∃ x : K, ∑ j : ↥S, a j * T j.val x ≤ ∑ j : ↥S, a j * b j.val := by
    let f : I → BoundedContinuousFunction X ℝ := fun i => ∑ j : ↥S, a j • j.val i
    obtain ⟨x,hx,hv⟩ := h f
    refine ⟨⟨x,hx⟩,?_⟩
    have h₁ : (∑ i, f i (x i)) = ∑ j : ↥S, a j * T j.val ⟨x,hx⟩ := by
      change _ = ∑ j : ↥S, a j * ∑ i, j.val i (x i)
      simp only [f,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
        smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    have h₂ : b f = ∑ j : ↥S, a j * b j.val := by
      simp only [b,f,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j : ↥S => fun i => a j * ∫ y, j.val i y ∂ν i)]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hi (j : ↥S) : Integrable (fun y => a j • j.val i y) (ν i) :=
        ((j.val i).integrable (ν i)).smul (a j)
      rw [integral_finsetSum _ (fun j _ => hi j)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [integral_smul,smul_eq_mul]
    rw [← h₁,← h₂]
    exact hv
  obtain ⟨p,hp⟩ := FinanceMoment.simultaneous T b ht
  let A : K → (I → X) := Subtype.val
  have ha : Measurable A := measurable_subtype_coe
  let μ := (p : Measure K).map A
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map ha.aemeasurable
  refine ⟨μ,hμ,?_,?_⟩
  · apply (ae_map_iff (μ := (p : Measure K)) ha.aemeasurable hc.measurableSet).mpr
    exact Filter.Eventually.of_forall fun x => x.property
  · intro i
    have hν : IsProbabilityMeasure (μ.map (fun x => x i)) :=
      Measure.isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map (measurable_pi_apply i).aemeasurable g.continuous.aestronglyMeasurable,
      show μ = (p : Measure K).map A from rfl,integral_map ha.aemeasurable
        (show Continuous (fun x : I → X => g (x i)) from g.continuous.comp (continuous_apply i)).aestronglyMeasurable]
    let f := fun j => if j = i then g else (0 : BoundedContinuousFunction X ℝ)
    have he := hp f
    change (∫ x, ∑ j, f j (x.val j) ∂(p : Measure K)) = ∑ j, ∫ y, f j y ∂ν j at he
    have hleft (x : K) : (∑ j, f j (x.val j)) = g (x.val i) := by
      rw [Finset.sum_eq_single i]
      · simp [f]
      · intro j _ hji
        simp [f,hji]
      · simp
    have hright : (∑ j, ∫ y, f j y ∂ν j) = ∫ y, g y ∂ν i := by
      rw [Finset.sum_eq_single i]
      · simp [f]
      · intro j _ hji
        simp [f,hji]
      · simp
    simp only [hleft,hright] at he
    exact he

#print axioms joint
end JointMoment
