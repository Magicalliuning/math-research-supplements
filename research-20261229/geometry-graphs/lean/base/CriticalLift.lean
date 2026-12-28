import Mathlib

/-! Exact copy of the three definitions on GitHub main.
Statement blob fb61d0ccf836f8178ab660908eee1d3d68f49f6c.
This reduction concerns the sharp threshold over all dimensions.
For the existing linear bound see Y. Shmalo, doi:10.5281/zenodo.25308811.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory

/-- The uniform probability measure on `K`. -/
noncomputable def uniformOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume K)⁻¹ • volume.restrict K

/-- `K` is a convex body: compact, convex, with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- `ν` is `n`-completely mixable: some coupling of `n` copies of `ν` has an a.s. constant sum. -/
def CompletelyMixable {d : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
    (∀ i, μ.map (fun x => x i) = ν) ∧
    ∃ s : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂μ, ∑ i, x i = s


open scoped ENNReal
open Set

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem mix_linear_image {d e n : ℕ} {ν : Measure (E d)}
    (h : CompletelyMixable n ν) (L : E d →L[ℝ] E e) :
    CompletelyMixable n (ν.map L) := by
  obtain ⟨μ, hμ, marg, s, hs⟩ := h
  let Φ : (Fin n → E d) → (Fin n → E e) := fun x i => L (x i)
  have hm : Measurable Φ := measurable_pi_lambda _ fun i =>
    L.continuous.measurable.comp (measurable_pi_apply i)
  refine ⟨μ.map Φ, Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, L s, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hm, ← marg i,
      Measure.map_map L.continuous.measurable (measurable_pi_apply i)]
    rfl
  · have hset : MeasurableSet {y : Fin n → E e | ∑ i, y i = L s} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    rw [ae_map_iff hm.aemeasurable hset]
    filter_upwards [hs] with x hx
    change ∑ i, L (x i) = L s
    rw [← map_sum, hx]

private theorem uniform_probability {d : ℕ} {K : Set (E d)} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  have h₀ : volume K ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2)
      (measure_mono interior_subset))
  have h₁ : volume K ≠ ⊤ := hK.1.measure_lt_top.ne
  constructor
  simp only [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h₀ h₁]

private theorem map_volume_product {m d k : ℕ} (e : E m ≃L[ℝ] (E d × E k)) :
    ∃ c : ℝ≥0∞, (volume : Measure (E m)).map e =
      c • (volume : Measure (E d)).prod (volume : Measure (E k)) := by
  have hp : Filter.Tendsto e (Filter.cocompact (E m)) (Filter.cocompact (E d × E k)) := by
    intro s hs
    obtain ⟨C,hC,hsub⟩ := Filter.mem_cocompact.mp hs
    refine Filter.mem_cocompact.mpr ⟨e.symm '' C, hC.image e.symm.continuous, ?_⟩
    intro x hx
    apply hsub
    intro he
    exact hx ⟨e x, he, e.symm_apply_apply x⟩
  let hHaar : ((volume : Measure (E m)).map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective hp
  let M := (volume : Measure (E d)).prod (volume : Measure (E k))
  refine ⟨↑(((volume : Measure (E m)).map e).addHaarScalarFactor M), ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul ((volume : Measure (E m)).map e) M

private theorem cylinder_body {m d k : ℕ} (e : E m ≃L[ℝ] (E d × E k))
    {K : Set (E d)} {B : Set (E k)} (hK : IsConvexBody K) (hB : IsConvexBody B) :
    IsConvexBody (e ⁻¹' (K ×ˢ B)) := by
  refine ⟨?_, (hK.2.1.prod hB.2.1).linear_preimage e.toLinearEquiv.toLinearMap, ?_⟩
  · have heq : e ⁻¹' (K ×ˢ B) = e.symm '' (K ×ˢ B) := by
      ext x
      constructor
      · exact fun hx => ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
    rw [heq]
    exact (hK.1.prod hB.1).image e.symm.continuous
  · have h : (interior (K ×ˢ B)).Nonempty := by
      rw [interior_prod_eq]
      exact hK.2.2.prod hB.2.2
    change (interior (e.toHomeomorph ⁻¹' (K ×ˢ B))).Nonempty
    rw [← e.toHomeomorph.preimage_interior]
    exact h.preimage e.toHomeomorph.surjective

theorem cylinder_projection {m d k : ℕ} (e : E m ≃L[ℝ] (E d × E k))
    {K : Set (E d)} {B : Set (E k)} (hK : IsConvexBody K) (hB : IsConvexBody B) :
    (uniformOn (e ⁻¹' (K ×ˢ B))).map (Prod.fst ∘ e) = uniformOn K := by
  obtain ⟨c, hc⟩ := map_volume_product e
  have hu : IsProbabilityMeasure (uniformOn (e ⁻¹' (K ×ˢ B))) :=
    uniform_probability (cylinder_body e hK hB)
  have hprob : IsProbabilityMeasure ((uniformOn (e ⁻¹' (K ×ˢ B))).map (Prod.fst ∘ e)) :=
    Measure.isProbabilityMeasure_map (measurable_fst.comp e.continuous.measurable).aemeasurable
  have hprop : ∃ t : ℝ≥0∞, (uniformOn (e ⁻¹' (K ×ˢ B))).map (Prod.fst ∘ e) =
       t • (volume : Measure (E d)).restrict K := by
    rw [← Measure.map_map measurable_fst e.continuous.measurable, uniformOn,
      Measure.map_smul, ← Measure.restrict_map e.continuous.measurable
        (hK.1.measurableSet.prod hB.1.measurableSet), hc, Measure.restrict_smul,
        ← Measure.prod_restrict, Measure.map_smul, Measure.map_smul, Measure.map_fst_prod,
        smul_smul, smul_smul]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := hprop
  have ht1 := hprob.measure_univ
  rw [ht, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at ht1
  rw [ht, ENNReal.eq_inv_of_mul_eq_one_left ht1]
  rfl

/-- The dimension is allowed to vary in the hypothesis. -/
theorem critical_iff_all :
    (∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))), 2 ≤ d → IsConvexBody K →
      CompletelyMixable (d + 1) (uniformOn K)) ↔
    (∀ (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ), 2 ≤ d → IsConvexBody K →
      d + 1 ≤ n → CompletelyMixable n (uniformOn K)) := by
  constructor
  · intro h d K n hd hK hn
    let k := n - (d + 1)
    have heq : n = (d + k) + 1 := by unfold k; omega
    let B : Set (E k) := Metric.closedBall 0 1
    have hB : IsConvexBody B := by
      refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
      exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ one_pos)⟩
    let e : E (d + k) ≃L[ℝ] (E d × E k) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
          finrank_euclideanSpace_fin])
    have hC := h (d+k) _ (by omega) (cylinder_body e hK hB)
    have hm := mix_linear_image hC ((ContinuousLinearMap.fst ℝ (E d) (E k)).comp
      e.toContinuousLinearMap)
    change CompletelyMixable (d+k+1) ((uniformOn (e ⁻¹' (K ×ˢ B))).map (Prod.fst ∘ e)) at hm
    rw [cylinder_projection e hK hB, ← heq] at hm
    exact hm
  · exact fun h d K hd hK => h d K (d+1) hd hK le_rfl

#print axioms critical_iff_all
end OMA.S_finance_convex_body_complete_mixability
