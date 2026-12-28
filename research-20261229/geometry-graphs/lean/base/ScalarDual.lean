import CompactMoments
import EmpiricalCoupling

/-!
A scalar test is sufficient for full vector complete mixability.
It suffices to find one balanced tuple for each bounded continuous function.
Different functions are allowed to use different tuples.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set
open scoped ENNReal

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

def fixedSum {d : ℕ} (n : ℕ) (K : Set (Euc d)) (s : Euc d) :
    Set (Fin n → Euc d) := {x | (∀ i, x i ∈ K) ∧ ∑ i, x i = s}

theorem fixedSum_compact {d n : ℕ} {K : Set (Euc d)} (hc : IsCompact K) (s : Euc d) :
    IsCompact (fixedSum n K s) :=
  (isCompact_pi_infinite (fun _ : Fin n => hc)).inter_right
    (isClosed_eq (by fun_prop : Continuous (fun x : Fin n → Euc d => ∑ i, x i)) continuous_const)

private theorem entry_ext {d n : ℕ} (hn : 0 < n) (ν : Measure (Euc d))
    [IsProbabilityMeasure ν] (μ : Measure (Fin n → Euc d)) [IsProbabilityMeasure μ]
    (he : ∀ f : BoundedContinuousFunction (Euc d) ℝ,
      (∫ x, ∑ i, f (x i) ∂μ) = (n : ℝ) * ∫ y, f y ∂ν) : entryLaw μ = ν := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hp : IsProbabilityMeasure (entryLaw μ) := by
    constructor
    simp only [entryLaw, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, preimage_univ, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel hn0 hnt]
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hi (i : Fin n) : Integrable (fun x : Fin n → Euc d => f (x i)) μ :=
    (f.compContinuous ⟨_, continuous_apply i⟩).integrable μ
  have hj (i : Fin n) : Integrable f (μ.map (fun x => x i)) := f.integrable _
  have hm (i : Fin n) : (∫ x, f x ∂(μ.map (fun y => y i))) = ∫ x, f (x i) ∂μ :=
    integral_map (measurable_pi_apply i).aemeasurable (hj i).aestronglyMeasurable
  rw [entryLaw, integral_smul_measure, integral_finsetSum_measure (fun i _ => hj i)]
  simp only [hm, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i), he, inv_mul_cancel_left₀
    (show (n : ℝ) ≠ 0 by positivity)]

/-- One scalar upper test on a compact constant-sum slice suffices. -/
theorem mix_of_scalar {d n : ℕ} (hn : 0 < n) {K : Set (Euc d)} (hc : IsCompact K)
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν] (s : Euc d)
    (h : ∀ f : BoundedContinuousFunction (Euc d) ℝ, ∃ x ∈ fixedSum n K s,
      ∑ i, f (x i) ≤ (n : ℝ) * ∫ y, f y ∂ν) :
    CompletelyMixable n ν := by
  classical
  let H := fixedSum n K s
  let : CompactSpace H := isCompact_iff_compactSpace.mp (fixedSum_compact hc s)
  let T (f : BoundedContinuousFunction (Euc d) ℝ) : BoundedContinuousFunction H ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : H => ∑ i, f (x.val i), continuous_finsetSum _ fun i _ =>
        f.continuous.comp ((continuous_apply i).comp continuous_subtype_val)⟩
  let b (f : BoundedContinuousFunction (Euc d) ℝ) := (n : ℝ) * ∫ y, f y ∂ν
  have ht (S : Finset (BoundedContinuousFunction (Euc d) ℝ)) (a : ↥S → ℝ) :
      ∃ x : H, ∑ j : ↥S, a j * T j.val x ≤ ∑ j : ↥S, a j * b j.val := by
    let f : BoundedContinuousFunction (Euc d) ℝ := ∑ j : ↥S, a j • j.val
    obtain ⟨x, hx, hv⟩ := h f
    refine ⟨⟨x,hx⟩, ?_⟩
    have h₁ : (∑ i, f (x i)) = ∑ j : ↥S, a j * T j.val ⟨x,hx⟩ := by
      change _ = ∑ j : ↥S, a j * ∑ i, j.val (x i)
      simp only [f, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h₂ : b f = ∑ j : ↥S, a j * b j.val := by
      have hi (j : ↥S) : Integrable (fun y => a j • j.val y) ν :=
        (j.val.integrable ν).smul (a j)
      simp only [b, f, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply]
      rw [integral_finsetSum _ (fun j _ => hi j), Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [integral_smul, smul_eq_mul, mul_left_comm]
    rw [← h₁, ← h₂]
    exact hv
  obtain ⟨p, hp⟩ := FinanceMoment.simultaneous T b ht
  let A : H → (Fin n → Euc d) := Subtype.val
  have ha : Measurable A := measurable_subtype_coe
  let μ := (p : Measure H).map A
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map ha.aemeasurable
  apply (average_iff hn ν).mpr
  refine ⟨μ, hμ, entry_ext hn ν μ ?_, s, ?_⟩
  · intro f
    have hc' : Continuous (fun x : Fin n → Euc d => ∑ i, f (x i)) := by fun_prop
    rw [show μ = (p : Measure H).map A from rfl,
      integral_map ha.aemeasurable hc'.aestronglyMeasurable]
    exact hp f
  · rw [show μ = (p : Measure H).map A from rfl, ae_map_iff ha.aemeasurable
      (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact Filter.Eventually.of_forall fun x => x.property.2

/-- A compact support with a scalar witness for every bounded continuous test.
The constant vector is chosen before the tests. -/
theorem mix_iff_scalar {d n : ℕ} (hn : 0 < n) {K : Set (Euc d)} (hc : IsCompact K)
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ x ∂ν, x ∈ K) :
    CompletelyMixable n ν ↔ ∃ s, ∀ f : BoundedContinuousFunction (Euc d) ℝ, ∃ x ∈ fixedSum n K s,
      ∑ i, f (x i) ≤ (n : ℝ) * ∫ y, f y ∂ν := by
  constructor
  · rintro ⟨μ, hp, hm, s, hs⟩
    have hK : ∀ᵐ x ∂μ, ∀ i, x i ∈ K := by
      apply ae_all_iff.mpr
      intro i
      have h' : ∀ᵐ y ∂(μ.map (fun x => x i)), y ∈ K := by rw [hm]; exact hsupp
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h'
    refine ⟨s, ?_⟩
    intro f
    let c := ∫ y, f y ∂ν
    let g (x : Euc d) := f x - c
    have hg : Integrable g ν := (f.integrable ν).sub (integrable_const c)
    have he : (∫ x, g x ∂ν) = 0 := by
      simp only [g, integral_sub (f.integrable ν) (integrable_const c), integral_const,
        probReal_univ, one_smul, c, sub_self]
    by_contra hh
    push Not at hh
    have hpos : ∀ᵐ x ∂μ, 0 < ∑ i, g (x i) := by
      filter_upwards [hK,hs] with x hx hx'
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact sub_pos.mpr (hh x ⟨hx,hx'⟩)
    have hz := (dual_contact hn hm hg (hpos.mono fun _ h => h.le)).2 he
    obtain ⟨x, h₁, h₂⟩ := (hpos.and hz).exists
    exact h₁.ne h₂.symm
  · rintro ⟨s,h⟩
    exact mix_of_scalar hn hc ν s h

#print axioms mix_iff_scalar

end OMA.S_finance_convex_body_complete_mixability
