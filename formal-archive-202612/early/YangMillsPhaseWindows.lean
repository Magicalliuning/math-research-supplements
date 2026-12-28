import YangMillsHausdorff
import YangMillsPhaseInfrared

/-! Full-support descent of a spectral window from averaged heat moments. -/
namespace YangMillsPhaseWindows
open Filter MeasureTheory Set
open scoped Topology Polynomial
noncomputable section

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] [MeasurableSpace I] [BorelSpace I]
variable (π : Measure I) [IsFiniteMeasure π]
abbrev Moment := YangMillsHausdorff.moment

omit [CompactSpace I] [MeasurableSpace I] [BorelSpace I] in
theorem continuous_of_moments (φ : I → FiniteMeasure unitInterval)
    (h : ∀ n, Continuous (fun i => Moment (φ i) n)) : Continuous φ := by
  apply continuous_iff_continuousAt.mpr
  intro i
  exact YangMillsHausdorff.weak_of_moments (fun n => (h n).tendsto i)

def test (μ : FiniteMeasure unitInterval) (f : C(unitInterval,ℝ)) :=
  ∫ x, f x ∂(μ : Measure unitInterval)

private theorem test_cont (f : C(unitInterval,ℝ)) :
    Continuous (fun μ : FiniteMeasure unitInterval => test μ f) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id
    (BoundedContinuousFunction.mkOfCompact f)

private theorem test_int (μ : FiniteMeasure unitInterval) (f : C(unitInterval,ℝ)) :
    Integrable f (μ : Measure unitInterval) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem avg_int (φ : I → FiniteMeasure unitInterval) (hc : Continuous φ)
    (f : C(unitInterval,ℝ)) : Integrable (fun i => test (φ i) f) π :=
  ((test_cont f).comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem average_test (φ : I → FiniteMeasure unitInterval) (μ : FiniteMeasure unitInterval)
    (hc : ∀ n, Continuous (fun i => Moment (φ i) n))
    (hm : ∀ n, (∫ i, Moment (φ i) n ∂π) = Moment μ n)
    (f : C(unitInterval,ℝ)) : (∫ i, test (φ i) f ∂π) = test μ f := by
  have hφ := continuous_of_moments φ hc
  let P (p : ℝ[X]) := p.toContinuousMapOn (Icc (0:ℝ) 1)
  have add (θ : FiniteMeasure unitInterval) (p q : ℝ[X]) :
      test θ (P (p+q)) = test θ (P p) + test θ (P q) := by
    unfold test
    simpa only [P,Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,Polynomial.eval_add] using!
      integral_add (test_int θ (P p)) (test_int θ (P q))
  have mono (θ : FiniteMeasure unitInterval) (n : ℕ) (r : ℝ) :
      test θ (P (Polynomial.monomial n r)) = r * Moment θ n := by
    change (∫ x : unitInterval, (Polynomial.monomial n r).eval (x:ℝ) ∂(θ : Measure _)) = _
    simp only [Polynomial.eval_monomial]
    exact integral_const_mul _ _
  have poly (p : ℝ[X]) : (∫ i, test (φ i) (P p) ∂π) = test μ (P p) := by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp_rw [add]; rw [integral_add (avg_int π φ hφ _) (avg_int π φ hφ _),a,b]
    | monomial n r => simp_rw [mono]; rw [integral_const_mul,hm]
  have nn (θ : FiniteMeasure unitInterval) : 0 ≤ Moment θ 0 := integral_nonneg (fun x => pow_nonneg x.property.1 _)
  let A := Moment μ 0 + 1
  have hA : 0 < A := by dsimp [A]; linarith [nn μ]
  apply eq_of_forall_dist_le
  intro ε hε
  let δ := ε/(3*A)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f δ hδ
  have error (θ : FiniteMeasure unitInterval) :
      ‖test θ f - test θ (P p)‖ ≤ δ * Moment θ 0 := by
    unfold test
    rw [← integral_sub (test_int θ f) (test_int θ (P p))]
    have hb (x : unitInterval) : ‖f x - (P p) x‖ ≤ δ := by
      rw [norm_sub_rev]
      exact ((P p - f).norm_coe_le_norm x).trans hp.le
    simpa [Moment,YangMillsHausdorff.moment] using norm_integral_le_of_norm_le_const (μ := (θ : Measure _)) (Eventually.of_forall hb)
  have ie := avg_int π φ hφ f
  have ip := avg_int π φ hφ (P p)
  have out : ‖(∫ i, test (φ i) f ∂π) - ∫ i, test (φ i) (P p) ∂π‖ ≤ δ * Moment μ 0 := by
    rw [← integral_sub ie ip, ← hm, ← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono (ie.sub ip).norm (((hc 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) (fun i => error (φ i))
  rw [poly] at out
  have last := dist_triangle (∫ i, test (φ i) f ∂π) (test μ (P p)) (test μ f)
  rw [dist_comm (test μ (P p)) (test μ f)] at last
  simp only [dist_eq_norm] at last ⊢
  have small : δ * A = ε/3 := by dsimp [δ]; field_simp
  have hle : δ * Moment μ 0 ≤ δ * A := mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) hδ.le
  linarith [error μ]

/-- A null average positive test vanishes at each phase, including a specified
phase having probability zero. Moment matching is sufficient. -/
theorem phase_test_zero [π.IsOpenPosMeasure] (φ : I → FiniteMeasure unitInterval)
    (μ : FiniteMeasure unitInterval) (hc : ∀ n, Continuous (fun i => Moment (φ i) n))
    (hm : ∀ n, (∫ i, Moment (φ i) n ∂π) = Moment μ n)
    (f : C(unitInterval,ℝ)) (hf : ∀ x, 0 ≤ f x) (hz : test μ f = 0) :
    ∀ i, test (φ i) f = 0 := by
  have hφ := continuous_of_moments φ hc
  have pos (i : I) : 0 ≤ test (φ i) f := integral_nonneg hf
  have ae := (integral_eq_zero_iff_of_nonneg pos
    (avg_int π φ hφ f)).mp ((average_test π φ μ hc hm f).trans hz)
  exact fun i => congrFun (Measure.eq_of_ae_eq ae ((test_cont f).comp hφ) continuous_const) i

def bump (a b : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun x => max 0 (min ((x:ℝ)-a) (b-(x:ℝ))), continuous_const.max
    ((continuous_subtype_val.sub continuous_const).min (continuous_const.sub continuous_subtype_val))⟩

private theorem bump_zero (μ : FiniteMeasure unitInterval) (a b : unitInterval) :
    test μ (bump a b) = 0 ↔ (μ : Measure unitInterval) (Ioo a b) = 0 := by
  have nn (x : unitInterval) : 0 ≤ bump a b x := le_max_left _ _
  rw [test,integral_eq_zero_iff_of_nonneg nn (test_int μ _)]
  change (∀ᵐ x ∂(μ : Measure unitInterval), bump a b x = 0) ↔ _
  rw [ae_iff]
  suffices he : {x : unitInterval | ¬ bump a b x = 0} = Ioo a b by rw [he]
  ext x
  change (¬ max 0 (min ((x:ℝ)-a) (b-(x:ℝ))) = 0) ↔ a < x ∧ x < b
  have hn : 0 ≤ max 0 (min ((x:ℝ)-a) (b-(x:ℝ))) := le_max_left _ _
  constructor
  · intro h
    have hpos := lt_of_le_of_ne hn (Ne.symm h)
    simpa [lt_min_iff,sub_pos] using hpos
  · intro h
    have hpos : 0 < min ((x:ℝ)-a) (b-(x:ℝ)) := lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2)
    exact (hpos.trans_le (le_max_right _ _)).ne'

theorem phase_window_zero [π.IsOpenPosMeasure] (φ : I → FiniteMeasure unitInterval)
    (μ : FiniteMeasure unitInterval) (hc : ∀ n, Continuous (fun i => Moment (φ i) n))
    (hm : ∀ n, (∫ i, Moment (φ i) n ∂π) = Moment μ n)
    (a b : unitInterval) (hz : (μ : Measure unitInterval) (Ioo a b) = 0) :
    ∀ i, (φ i : Measure unitInterval) (Ioo a b) = 0 := by
  intro i
  apply (bump_zero _ _ _).mp
  exact phase_test_zero π φ μ hc hm _ (fun _ => le_max_left _ _) ((bump_zero μ a b).mpr hz) i

end
end YangMillsPhaseWindows
