import ScalarDual
import Ellipsoid

/-!
One scalar quadrature question equivalent to the vector coupling problem.
The balance vector is forced by the marginal. The scalar test can demand exact
equality since a constant-sum slice of a convex product is connected.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set
open scoped ENNReal

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem fixedSum_convex {d n : ℕ} {K : Set (V d)} (hc : Convex ℝ K) (s : V d) :
    Convex ℝ (fixedSum n K s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => hc (hx.1 i) (hy.1 i) ha hb hab, ?_⟩
  change ∑ i, (a • x i + b • y i) = s
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hx.2, hy.2,
      ← add_smul, hab, one_smul]

theorem forced_sum {d n : ℕ} {ν : Measure (V d)}
    (hi : Integrable (fun x => x) ν)
    {μ : Measure (Fin n → V d)} [IsProbabilityMeasure μ]
    (hm : ∀ i, μ.map (fun x => x i) = ν)
    {s : V d} (hs : ∀ᵐ x ∂μ, ∑ i, x i = s) :
    s = n • ∫ x, x ∂ν := by
  have hj (i : Fin n) : Integrable (fun x => x) (μ.map (fun y => y i)) := by
    rw [hm]
    exact hi
  have hk (i : Fin n) : Integrable (fun x => x i) μ :=
    (integrable_map_measure (hj i).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp (hj i)
  have he (i : Fin n) : (∫ x, x i ∂μ) = ∫ x, x ∂ν := by
    rw [← hm i]
    exact (integral_map (μ := μ) (φ := fun x : Fin n → V d => x i) (f := fun x => x)
      (measurable_pi_apply i).aemeasurable (hj i).aestronglyMeasurable).symm
  have hs' : (∫ x, ∑ i, x i ∂μ) = ∫ _x, s ∂μ := integral_congr_ae hs
  rw [integral_finsetSum _ (fun i _ => hk i), integral_const, probReal_univ, one_smul] at hs'
  simpa only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hs'.symm

private theorem scalar_upper {d n : ℕ} (hn : 0 < n) {K : Set (V d)}
    (ν : Measure (V d)) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K)
    (hi : Integrable (fun x => x) ν)
    (h : CompletelyMixable n ν) (f : V d → ℝ)
    (hfi : Integrable f ν) :
    ∃ x ∈ fixedSum n K (n • ∫ y, y ∂ν), ∑ i, f (x i) ≤ (n : ℝ) * ∫ y, f y ∂ν := by
  obtain ⟨μ, hp, hm, s, hs⟩ := h
  have heq := forced_sum hi hm hs
  have hK : ∀ᵐ x ∂μ, ∀ i, x i ∈ K := by
    apply ae_all_iff.mpr
    intro i
    have h' : ∀ᵐ y ∂(μ.map (fun x => x i)), y ∈ K := by rw [hm]; exact hsupp
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h'
  let c := ∫ y, f y ∂ν
  let g (x : V d) := f x - c
  have hg : Integrable g ν := hfi.sub (integrable_const c)
  have he : (∫ x, g x ∂ν) = 0 := by
    simp only [g, integral_sub hfi (integrable_const c), integral_const,
      probReal_univ, one_smul, c, sub_self]
  by_contra hh
  push Not at hh
  have hpos : ∀ᵐ x ∂μ, 0 < ∑ i, g (x i) := by
    filter_upwards [hK,hs] with x hx hx'
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact sub_pos.mpr (hh x ⟨hx,hx'.trans heq⟩)
  have hz := (dual_contact hn hm hg (hpos.mono fun _ h => h.le)).2 he
  obtain ⟨x, h₁, h₂⟩ := (hpos.and hz).exists
  exact h₁.ne h₂.symm

theorem uniformOn_ae {d : ℕ} {K : Set (V d)} (hc : IsCompact K) :
    ∀ᵐ x ∂uniformOn K, x ∈ K := by
  have h : ∀ᵐ x ∂(volume : Measure (V d)).restrict K, x ∈ K :=
    ae_restrict_mem hc.measurableSet
  rw [ae_iff, uniformOn, Measure.smul_apply, ae_iff.mp h, smul_zero]

private theorem integrable_on_support {d : ℕ} {K : Set (V d)} (hc : IsCompact K)
    (ν : Measure (V d)) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K)
    {F : Type} [NormedAddCommGroup F] {f : V d → F} (hf : Continuous f) : Integrable f ν := by
  have hi : Integrable f (ν.restrict K) :=
    ContinuousOn.integrableOn_compact hc hf.continuousOn
  rw [Measure.restrict_eq_self_of_ae_mem hsupp] at hi
  exact hi

/-- Equal-weight quadrature exact on the coordinate functions and any one
extra continuous observable. The points may depend on that observable. -/
theorem convex_quadrature_iff {d n : ℕ} (hn : 0 < n) {K : Set (V d)}
    (hc : IsCompact K) (hv : Convex ℝ K)
    (ν : Measure (V d)) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K) :
    CompletelyMixable n ν ↔ ∀ f : V d → ℝ, Continuous f →
      ∃ x ∈ fixedSum n K (n • ∫ y, y ∂ν), ∑ i, f (x i) = (n : ℝ) * ∫ y, f y ∂ν := by
  constructor
  · intro h f hf
    have hi : Integrable (fun y => y) ν := integrable_on_support hc ν hsupp continuous_id
    obtain ⟨x,hx,hl⟩ := scalar_upper hn ν hsupp hi h f (integrable_on_support hc ν hsupp hf)
    obtain ⟨y,hy,hr⟩ := scalar_upper hn ν hsupp hi h (fun z => -f z)
      (integrable_on_support hc ν hsupp hf.neg)
    simp only [Finset.sum_neg_distrib, integral_neg, mul_neg, neg_le_neg_iff] at hr
    have hF : Continuous (fun z : Fin n → V d => ∑ i, f (z i)) :=
      continuous_finsetSum _ fun i _ => hf.comp (continuous_apply i)
    exact (fixedSum_convex hv _).isPreconnected.intermediate_value hx hy hF.continuousOn
      ⟨hl,hr⟩
  · intro h
    apply mix_of_scalar hn hc ν (n • ∫ y, y ∂ν)
    intro f
    obtain ⟨x,hx,he⟩ := h f f.continuous
    exact ⟨x,hx,he.le⟩

/-- Statement in precisely the original Euclidean volume normalization. -/
theorem body_quadrature_iff {d n : ℕ} (hn : 0 < n) {K : Set (V d)} (hK : IsConvexBody K) :
    CompletelyMixable n (uniformOn K) ↔ ∀ f : V d → ℝ, Continuous f →
      ∃ x : Fin n → V d, (∀ i, x i ∈ K) ∧
        ∑ i, x i = n • (∫ y, y ∂uniformOn K) ∧
        ∑ i, f (x i) = (n : ℝ) * ∫ y, f y ∂uniformOn K := by
  have hu := uniformOn_probability hK
  rw [convex_quadrature_iff hn hK.1 hK.2.1 _ (uniformOn_ae hK.1)]
  simp only [fixedSum, Set.mem_ofPred_eq, and_assoc]

#print axioms body_quadrature_iff

end OMA.S_finance_convex_body_complete_mixability
