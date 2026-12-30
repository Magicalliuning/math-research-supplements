import ConeBase

/-! Simultaneous one-sided moment constraints on a compact space.
Only nonnegative multipliers are needed. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Positive

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private def blend (p q : ProbabilityMeasure X)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X), by
    constructor
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ← ENNReal.ofReal_add ha hb,h,ENNReal.ofReal_one]⟩

private lemma blend_int (p q : ProbabilityMeasure X) (f : BoundedContinuousFunction X ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    (∫ x, f x ∂(blend p q a b ha hb h : Measure X)) =
      a * (∫ x, f x ∂(p : Measure X)) + b * ∫ x, f x ∂(q : Measure X) := by
  change (∫ x, f x ∂(ENNReal.ofReal a • (p : Measure X) +
    ENNReal.ofReal b • (q : Measure X))) = _
  rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
      integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rfl

lemma price {I : Type} [Fintype I] (L : (I → ℝ) →L[ℝ] ℝ)
    {u : ℝ} (hu : ∀ x ≤ (0 : I → ℝ), L x < u) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ x : I → ℝ, L x = ∑ i, a i * x i := by
  classical
  refine ⟨fun i => L (Pi.single i 1),?_,?_⟩
  · intro i
    by_contra! hn
    let t := u / L (Pi.single i 1)
    have hu0 := hu 0 le_rfl
    rw [map_zero] at hu0
    have ht : t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hu0.le hn.le
    have hle : t • (Pi.single i (1:ℝ) : I → ℝ) ≤ 0 := by
      intro j
      exact mul_nonpos_of_nonpos_of_nonneg ht ((show (0:I → ℝ) ≤ Pi.single i 1 from Pi.single_nonneg.mpr zero_le_one) j)
    have hlt := hu _ hle
    unfold t at hlt
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at hlt
    exact hlt.false
  intro x
  calc
    L x = L (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, L (Pi.single i 1) * x i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 by
        rw [← Pi.single_smul,smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]

variable [CompactSpace X] {I : Type}

theorem simultaneous (T : I → BoundedContinuousFunction X ℝ)
    (h : ∀ (s : Finset I) (a : ↥s → ℝ), (∀ i, 0 ≤ a i) →
      ∃ x : X, ∑ i : ↥s, a i * T i.val x ≤ 0) :
    ∃ p : ProbabilityMeasure X, ∀ i, (∫ x, T i x ∂(p : Measure X)) ≤ 0 := by
  classical
  let C (i : I) := {p : ProbabilityMeasure X | (∫ x, T i x ∂(p : Measure X)) ≤ 0}
  have hc (i : I) : IsClosed (C i) :=
    isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T i))
      continuous_const
  have hs (s : Finset I) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    let A (p : ProbabilityMeasure X) (j : ↥s) := ∫ x, T j.val x ∂(p : Measure X)
    have ha : Continuous A := continuous_pi fun j =>
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction _
    have hv : Convex ℝ (range A) := by
      rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b h₁ h₂ he
      refine ⟨blend p q a b h₁ h₂ he,?_⟩
      funext i
      exact blend_int _ _ _ _ _ _ _ _
    by_cases hd : Disjoint (Iic (0 : ↥s → ℝ)) (range A)
    · obtain ⟨L,u,v,h₁,h₂,h₃⟩ := geometric_hahn_banach_closed_compact
        (convex_Iic _) isClosed_Iic hv (isCompact_range ha) hd
      obtain ⟨a,hn,he⟩ := price L h₁
      obtain ⟨x,hx⟩ := h s a hn
      let p : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩
      have hA : A p = fun i => T i.val x := by
        funext i
        exact integral_dirac (T i.val) x
      have hl := (h₁ _ (show (0 : ↥s → ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl)).trans
        (h₂.trans (h₃ _ (mem_range_self p)))
      rw [map_zero,hA,he] at hl
      exact (hl.not_ge hx).elim
    obtain ⟨y,hy,p,rfl⟩ := not_disjoint_iff.mp hd
    exact ⟨p,mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hy ⟨i,hi⟩⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.inter_iInter_nonempty C hc hs
  exact ⟨p,fun i => mem_iInter.mp hp i⟩

end Wang.Positive
