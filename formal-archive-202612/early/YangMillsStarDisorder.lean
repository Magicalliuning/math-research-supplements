import YangMillsWilsonSmallBall
import YangMillsWilsonPeeling

namespace YangMillsStarDisorder
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsPlaquette YangMillsCycle YangMillsWilsonSmallBall
open YangMillsMatrixBalls YangMillsWilsonPeeling YangMillsResponse YangMillsReplica
open Set MeasureTheory YangMillsCut
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup}

/-- A retained loop with one freely varying link transfers the local
nonlinear cost to a positive expectation in the original normalized law.
Only the center of the small ball may depend on the frozen links. -/
theorem private_link_gain (hg : g.IsSimple) :
    ∃ η : ℝ, 0 < η ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val) (β : ℝ) (_ : 1 ≤ β)
      (e : Edge l) (F : Configuration g l → ℝ) (_ : Continuous F) (_ : ∀ U, 0 ≤ F U)
      (K : ℝ) (_ : 0 ≤ K), (∀ U, ∃ a : g.image, ∀ z, η/Real.sqrt β < chord z a →
        K ≤ F (Function.update U e z)) → 7*K/8 ≤ ∫ U, F U ∂wilsonLaw g l β C.haar := by
  obtain ⟨η,hη,small⟩ := uniform_link_ball hg
  refine ⟨η,hη,?_⟩
  intro C l hl β hb e F cF nn K nK cut
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  have row (U : Configuration g l) : 7*K/8 ≤
      ∫ z, conditional C U e β z*F (Function.update U e z) ∂C.haar := by
    obtain ⟨a,ha⟩ := cut U
    let B := ball a (η/Real.sqrt β)
    have mb : MeasurableSet B := by
      apply IsClosed.measurableSet
      exact isClosed_le (((continuous_subtype_val.comp continuous_subtype_val).sub
        (continuous_const (y := a.val.val))).norm) continuous_const
    let w := conditional C U e β
    have iw : Integrable w C.haar := compact_int _ (conditional_cont ..)
    have low := small C l hl U e β hb a
    have tot := integral_add_compl mb iw
    rw [conditional_one] at tot
    have mass : 7/8 ≤ ∫ z in Bᶜ, w z ∂C.haar := by change (∫ z in B,w z ∂C.haar) ≤ 1/8 at low; linarith
    have upd : Continuous (Function.update U e) := by
      apply continuous_pi
      intro j
      by_cases h : j=e
      · subst j; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne h]
        exact continuous_const
    have ig : Integrable (fun z => w z*F (Function.update U e z)) C.haar :=
      compact_int _ ((conditional_cont ..).mul (cF.comp upd))
    have cmp : (∫ z in Bᶜ, K*w z ∂C.haar) ≤ ∫ z in Bᶜ, w z*F (Function.update U e z) ∂C.haar := by
      apply setIntegral_mono_on ((iw.const_mul K).integrableOn) ig.integrableOn mb.compl
      intro z hz
      rw [mul_comm K]
      apply mul_le_mul_of_nonneg_left (ha z (lt_of_not_ge hz)) (conditional_pos ..).le
    rw [integral_const_mul] at cmp
    have total := integral_add_compl mb ig
    have pos : 0 ≤ ∫ z in B, w z*F (Function.update U e z) ∂C.haar :=
      integral_nonneg fun z => mul_nonneg (conditional_pos ..).le (nn _)
    linarith [mul_le_mul_of_nonneg_left mass nK]
  have h := transfer C β e (fun U => -F U) cF.neg (-(7*K/8)) (fun U => by
    simp_rw [mul_neg,integral_neg]
    linarith [row U])
  rw [integral_neg] at h
  linarith

end
end YangMillsStarDisorder
