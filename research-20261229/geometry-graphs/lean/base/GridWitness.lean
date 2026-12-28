import BoxApprox

/-!
An integer-valued finite grid witness exists whenever uniform complete
mixability fails. No finite cutoff on the grid resolution is assumed.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem integrable_upper {d n : ℕ} (hn : 0 < n) {K : Set (V d)}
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


def GridCriterion {d : ℕ} (n : ℕ) (K : Set (V d)) (ν : Measure (V d)) : Prop :=
  ∀ (k : ℕ) (a : (Fin d → ℤ) → ℤ), 0 < k → (Function.support a).Finite →
    ∃ x ∈ fixedSum n K (n • ∫ y, y ∂ν),
      ∑ i, boxValue k a (x i) ≤ (n : ℝ) * ∫ y, boxValue k a y ∂ν

private theorem approx_scalar {d n : ℕ} {K : Set (V d)} (hc : IsCompact K)
    (ν : Measure (V d)) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K)
    (h : GridCriterion n K ν) (f : BoundedContinuousFunction (V d) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ fixedSum n K (n • ∫ y, y ∂ν), ∑ i, f (x i) ≤
      (n : ℝ) * (∫ y, f y ∂ν) + 2*n*ε := by
  obtain ⟨k,a,hk,ha,hclose⟩ := approx_by_boxes hc f f.continuous hε
  obtain ⟨x,hx,hv⟩ := h k a hk ha
  refine ⟨x,hx,?_⟩
  let t (x : V d) := boxValue k a x / k
  have hi : Integrable t ν := (boxValue_integrable k hc ν hsupp a).div_const _
  have h₁ : (∑ i, f (x i)) ≤ (∑ i, t (x i)) + (n : ℝ)*ε := by
    have he (i : Fin n) : f (x i) ≤ t (x i)+ε := by
      have h₂ : |t (x i)-f (x i)| < ε := hclose _ (hx.1 i)
      linarith [(abs_lt.mp h₂).1]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum
        (s := Finset.univ) (fun i _ => he i)
  have h₂ : (∑ i, t (x i)) ≤ (n : ℝ) * ∫ y, t y ∂ν := by
    simp only [t, integral_div, ← Finset.sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hv (by positivity)
  have h₃ : (∫ y, t y ∂ν) ≤ (∫ y, f y ∂ν)+ε := by
    have hb : ∀ᵐ y ∂ν, t y ≤ f y+ε := by
      filter_upwards [hsupp] with y hy
      have h₂ : |t y-f y| < ε := hclose y hy
      linarith [(abs_lt.mp h₂).2]
    have h' := integral_mono_ae hi ((f.integrable ν).add (integrable_const ε)) hb
    change (∫ y, t y ∂ν) ≤ (∫ y, f y + ε ∂ν) at h'
    simpa only [integral_add (f.integrable ν) (integrable_const ε), integral_const, probReal_univ,
      one_smul] using h'
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) n)]

theorem mix_iff_grid {d n : ℕ} (hn : 0 < n) {K : Set (V d)} (hc : IsCompact K)
    (ν : Measure (V d)) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K) :
    CompletelyMixable n ν ↔ GridCriterion n K ν := by
  constructor
  · intro h k a _ _
    have hi : Integrable (fun x => x) (ν.restrict K) :=
      ContinuousOn.integrableOn_compact hc continuous_id.continuousOn
    rw [Measure.restrict_eq_self_of_ae_mem hsupp] at hi
    exact integrable_upper hn ν hsupp hi h _ (boxValue_integrable k hc ν hsupp a)
  · intro h
    apply mix_of_scalar hn hc ν (n • ∫ y, y ∂ν)
    intro f
    let H := fixedSum n K (n • ∫ y, y ∂ν)
    let F (x : Fin n → V d) := ∑ i, f (x i)
    let b := (n : ℝ) * ∫ y, f y ∂ν
    have hF : Continuous F := continuous_finsetSum _ fun i _ =>
      f.continuous.comp (continuous_apply i)
    have hC : IsCompact H := fixedSum_compact hc _
    have hN : H.Nonempty := by
      obtain ⟨x,hx,_⟩ := approx_scalar hc ν hsupp h f (ε := 1) zero_lt_one
      exact ⟨x,hx⟩
    obtain ⟨x,hx,hm⟩ := hC.exists_isMinOn hN hF.continuousOn
    refine ⟨x,hx,?_⟩
    change F x ≤ b
    by_contra! hb
    let ε : ℝ := (F x - b) / (4*n)
    have hε : 0 < ε := div_pos (sub_pos.mpr hb) (by positivity)
    obtain ⟨y,hy,hv⟩ := approx_scalar hc ν hsupp h f hε
    have hw : F x ≤ b + 2*(n : ℝ)*ε := (hm hy).trans hv
    have he : 4*(n : ℝ)*ε = F x - b :=
      mul_div_cancel₀ _ (by positivity : 4*(n : ℝ) ≠ 0)
    linarith

/-- Every counterexample admits a single finite table separating all exact
balanced tuples. The integral uses the same volume normalization as main. -/
theorem finite_grid_witness {d n : ℕ} (hn : 0 < n) {K : Set (V d)} (hK : IsConvexBody K) :
    ¬ CompletelyMixable n (uniformOn K) ↔
      ∃ (k : ℕ) (a : (Fin d → ℤ) → ℤ), 0 < k ∧ (Function.support a).Finite ∧
        ∀ x ∈ fixedSum n K (n • ∫ y, y ∂uniformOn K),
          (n : ℝ) * (∫ y, boxValue k a y ∂uniformOn K) < ∑ i, boxValue k a (x i) := by
  have hu := uniformOn_probability hK
  rw [mix_iff_grid hn hK.1 _ (uniformOn_ae hK.1), GridCriterion]
  push Not
  rfl

#print axioms finite_grid_witness

end OMA.S_finance_convex_body_complete_mixability
