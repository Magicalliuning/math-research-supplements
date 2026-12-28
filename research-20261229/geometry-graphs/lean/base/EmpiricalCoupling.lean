import CriticalLift

/-!
A constant-sum law with the required average marginal is sufficient.
Concatenation reduces fixed-body verification to a finite interval of copy counts.
The last result records the scalar dual bound and its equality case.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set
open scoped ENNReal

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The average distribution of an entry of a random array. -/
noncomputable def entryLaw {d n : ℕ} (μ : Measure (Fin n → Space d)) : Measure (Space d) :=
  (n : ℝ≥0∞)⁻¹ • (∑ i : Fin n, μ.map (fun x => x i))

/-- The empirical-law formulation used by geometric certificates. -/
theorem average_iff {d n : ℕ} (hn : 0 < n) (ν : Measure (Space d)) :
    CompletelyMixable n ν ↔
      ∃ μ : Measure (Fin n → Space d), IsProbabilityMeasure μ ∧ entryLaw μ = ν ∧
        ∃ s : Space d, ∀ᵐ x ∂μ, ∑ i, x i = s := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  constructor
  · rintro ⟨μ, hp, hm, hs⟩
    refine ⟨μ, hp, ?_, hs⟩
    ext t
    simp only [entryLaw, Measure.smul_apply, smul_eq_mul, hm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.inv_mul_cancel_left hn0 hnt]
  · rintro ⟨μ, hp, rfl, s, hs⟩
    let _ : NeZero n := ⟨hn.ne'⟩
    let R : Fin n → (Fin n → Space d) → (Fin n → Space d) :=
      fun k x i => x (i+k)
    have hm (k : Fin n) : Measurable (R k) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i+k)
    let γ : Measure (Fin n → Space d) := (n : ℝ≥0∞)⁻¹ • ∑ k, μ.map (R k)
    refine ⟨γ, ?_, ?_, s, ?_⟩
    · constructor
      simp only [γ, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
        Measure.map_apply (hm _) MeasurableSet.univ, preimage_univ, measure_univ,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        ENNReal.inv_mul_cancel hn0 hnt]
    · intro i
      apply Measure.ext
      intro t ht
      rw [Measure.map_apply (measurable_pi_apply i) ht]
      have heval (j : Fin n) : (μ.map (fun x => x j)) t = μ ((fun x => x j) ⁻¹' t) :=
        Measure.map_apply (measurable_pi_apply j) ht
      simp only [γ, entryLaw, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
        Measure.map_apply (hm _) ((measurable_pi_apply i) ht),
        heval]
      exact congrArg ((n : ℝ≥0∞)⁻¹ * ·)
        (Equiv.sum_comp (Equiv.addLeft i) (fun j : Fin n => μ ((fun x => x j) ⁻¹' t)))
    · have hz (k : Fin n) : ∀ᵐ y ∂(μ.map (R k)), ∑ i, y i = s := by
        rw [ae_map_iff (hm k).aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
        filter_upwards [hs] with x hx
        exact (Equiv.sum_comp (Equiv.addRight k) x).trans hx
      rw [ae_iff]
      simp only [γ, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
        fun k => ae_iff.mp (hz k), Finset.sum_const_zero, mul_zero]

/-- Concatenation of two jointly sampled blocks. -/
theorem mix_add {d n m : ℕ} {ν : Measure (Space d)}
    (h : CompletelyMixable n ν) (g : CompletelyMixable m ν) :
    CompletelyMixable (n+m) ν := by
  obtain ⟨μ, hp, hμ, s, hs⟩ := h
  obtain ⟨ρ, hq, hρ, t, ht⟩ := g
  let A : ((Fin n → Space d) × (Fin m → Space d)) → Fin (n+m) → Space d :=
    fun z => Fin.append z.1 z.2
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_def, A, Fin.append_left] using (measurable_pi_apply j).comp
        (measurable_fst (α := Fin n → Space d) (β := Fin m → Space d))
    · simpa only [Function.comp_def, A, Fin.append_right] using (measurable_pi_apply j).comp
        (measurable_snd (α := Fin n → Space d) (β := Fin m → Space d))
  refine ⟨(μ.prod ρ).map A, Measure.isProbabilityMeasure_map hA.aemeasurable, ?_, s+t, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hA]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_def, A, Fin.append_left]
      change Measure.map ((fun x => x j) ∘ Prod.fst) (μ.prod ρ) = ν
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, hμ]
    · simp only [Function.comp_def, A, Fin.append_right]
      change Measure.map ((fun x => x j) ∘ Prod.snd) (μ.prod ρ) = ν
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, hρ]
  · rw [ae_map_iff hA.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz hz'
    simp only [A, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hz, hz']

theorem mix_all_of_window {d b : ℕ} (hb : 0 < b) {ν : Measure (Space d)}
    (h : ∀ n, b ≤ n → n < 2*b → CompletelyMixable n ν) :
    ∀ n, b ≤ n → CompletelyMixable n ν := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 2*b
    · exact h n hn hsmall
    · have h₁ := h b le_rfl (by omega)
      have h₂ := ih (n-b) (by omega) (by omega)
      simpa only [Nat.add_sub_of_le hn] using mix_add h₁ h₂

/-- A dual test function has nonnegative mean. At mean zero each coupling is calibrated. -/
theorem dual_contact {d n : ℕ} (hn : 0 < n) {ν : Measure (Space d)}
    {μ : Measure (Fin n → Space d)} (hm : ∀ i, μ.map (fun x => x i) = ν)
    {f : Space d → ℝ} (hf : Integrable f ν)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ ∑ i, f (x i)) :
    0 ≤ (∫ x, f x ∂ν) ∧ ((∫ x, f x ∂ν) = 0 → ∀ᵐ x ∂μ, ∑ i, f (x i) = 0) := by
  have hi (i : Fin n) : Integrable f (μ.map (fun x => x i)) := by rw [hm]; exact hf
  have hj (i : Fin n) : Integrable (fun x => f (x i)) μ :=
    (integrable_map_measure (hi i).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp (hi i)
  have he (i : Fin n) : (∫ x, f (x i) ∂μ) = ∫ y, f y ∂ν := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (hi i).aestronglyMeasurable, hm]
  have hfint : Integrable (fun x => ∑ i, f (x i)) μ :=
    integrable_finsetSum _ fun i _ => hj i
  have hsum : (∫ x, ∑ i, f (x i) ∂μ) = (n : ℝ) * ∫ y, f y ∂ν := by
    rw [integral_finsetSum _ fun i _ => hj i]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · have h := integral_nonneg_of_ae hpos
    rw [hsum] at h
    exact nonneg_of_mul_nonneg_right h (by positivity : 0 < (n : ℝ))
  · intro h
    apply (integral_eq_zero_iff_of_nonneg_ae hpos hfint).mp
    rw [hsum, h, mul_zero]

#print axioms average_iff
#print axioms mix_all_of_window
#print axioms dual_contact

end OMA.S_finance_convex_body_complete_mixability
