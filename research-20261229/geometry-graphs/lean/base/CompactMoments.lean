import Mathlib

/-!
Compact moment feasibility by finite-dimensional separation. The index type of
the constraints is arbitrary. The witnesses can be individual points even
though the conclusion is existence of a probability solving every constraint.
-/

open MeasureTheory Set Topology
open scoped ENNReal

namespace FinanceMoment

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def probMix (p q : ProbabilityMeasure X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add ha hb, h, ENNReal.ofReal_one]⟩

private theorem integral_mix (p q : ProbabilityMeasure X) (f : BoundedContinuousFunction X ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    (∫ x, f x ∂(probMix p q a b ha hb h : Measure X)) =
      a * (∫ x, f x ∂(p : Measure X)) + b * ∫ x, f x ∂(q : Measure X) := by
  change (∫ x, f x ∂(ENNReal.ofReal a • (p : Measure X) +
    ENNReal.ofReal b • (q : Measure X))) = _
  rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

private theorem linear_coeff {I : Type} [Fintype I] (L : (I → ℝ) →L[ℝ] ℝ) :
    ∃ c : I → ℝ, ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
  classical
  refine ⟨fun i => L (Pi.single i 1), ?_⟩
  intro v
  calc
    L v = L (∑ i, Pi.single i (v i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, L (Pi.single i 1) * v i := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      have e : (Pi.single i (v i) : I → ℝ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e, map_smul, smul_eq_mul, mul_comm]

variable [CompactSpace X] {F : Type}

/-- Real moment tests on a compact space. -/
theorem simultaneous (T : F → BoundedContinuousFunction X ℝ) (b : F → ℝ)
    (h : ∀ (s : Finset F) (a : ↥s → ℝ),
        ∃ x : X, ∑ j : ↥s, a j * T j.val x ≤ ∑ j : ↥s, a j * b j.val) :
    ∃ p : ProbabilityMeasure X, ∀ i, (∫ x, T i x ∂(p : Measure X)) = b i := by
  classical
  let C (i : F) : Set (ProbabilityMeasure X) :=
    {p | (∫ x, T i x ∂(p : Measure X)) = b i}
  have hc (i : F) : IsClosed (C i) :=
    isClosed_eq (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T i))
      continuous_const
  have hf (s : Finset F) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    let A (p : ProbabilityMeasure X) (j : ↥s) := ∫ x, T j.val x ∂(p : Measure X)
    have ha : Continuous A := continuous_pi fun j =>
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T j.val)
    have hv : Convex ℝ (range A) := by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
      refine ⟨probMix p q a b ha hb hab, ?_⟩
      funext j
      exact integral_mix p q (T j.val) a b ha hb hab
    have ht : (fun j : ↥s => b j.val) ∈ range A := by
      by_contra hh
      obtain ⟨L, u, h₁, h₂⟩ :=
        geometric_hahn_banach_point_closed hv (isCompact_range ha).isClosed hh
      obtain ⟨c, hc'⟩ := linear_coeff L
      obtain ⟨x, hx⟩ := h s c
      let p : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
      have he : A p = fun j : ↥s => T j.val x := by
        funext j
        change (∫ y, T j.val y ∂Measure.dirac x) = _
        exact integral_dirac _ _
      have hl := lt_trans h₁ (h₂ (A p) (mem_range_self p))
      rw [he, hc', hc'] at hl
      exact (not_lt_of_ge hx) hl
    obtain ⟨p, hp⟩ := ht
    refine ⟨p, mem_univ _, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    exact congrFun hp ⟨i,hi⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.inter_iInter_nonempty C hc hf
  exact ⟨p, fun i => mem_iInter.mp hp i⟩

#print axioms simultaneous

end FinanceMoment
