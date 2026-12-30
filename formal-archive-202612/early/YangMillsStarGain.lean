import YangMillsStarDisorder
import YangMillsStarRemainder

namespace YangMillsStarGain
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsMatrixBalls YangMillsStarDisorder YangMillsStarRemainder
open Set MeasureTheory
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup}

/-- Uniform lower bound for the normalized Wilson expectation. The free-link
hypothesis says one staple-pair loop bounds its chord contribution to Y.
The radial log-partition hypotheses are independent of all volume parameters. -/
theorem effective_gain (hg : g.IsSimple) :
    ∃ η : ℝ, 0 < η ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (_ : 1 < l.val) (β : ℝ) (_ : 3 ≤ β)
      (L A : ℝ → ℝ) (_ : ∀ t, HasDerivAt L (A t) t)
      (_ : ∀ x t : ℝ, 0 ≤ x → x ≤ t → 0 < t → A t*x ≤ A x*t)
      (_ : MonotoneOn (fun t => t*(1-A t)) (Ici 0)) (_ : ∀ t : ℝ, 0 ≤ t → t*(1-A t) ≤ 3/2)
      (D : Configuration g l → ℝ) (_ : Continuous D) (_ : ∀ U, D U ∈ Icc 0 6) (e : Edge l),
      (∀ U, ∃ a : g.image, ∀ z, let d := D (Function.update U e z)
        chord z a ^ 2 / 4 ≤ 6*d-d^2/2) →
      7*η^4/(294912*β) ≤ ∫ U, remainder L A β (D U) ∂wilsonLaw g l β C.haar := by
  obtain ⟨η,pos,gain⟩ := private_link_gain hg
  refine ⟨η,pos,?_⟩
  intro C l hl β hb L A hL ratio qinc qupper D cD range e privateEdge
  have bp : 0 < β := by linarith
  have cL := continuous_iff_continuousAt.mpr fun x => (hL x).continuousAt
  have cF : Continuous (fun U => remainder L A β (D U)) := by
    unfold remainder
    fun_prop
  have low U := remainder_lower L A hL ratio qinc qupper hb (range U).1 (range U).2
  have res := gain C l hl β (by linarith) e _ cF (fun U => (by positivity : 0 ≤ β*(D U)^2/64).trans (low U))
    (η^4/(36864*β)) (by positivity) (fun U => by
      obtain ⟨a,edgeBound⟩ := privateEdge U
      refine ⟨a,fun z hz => loop_threshold bp ?_ (edgeBound z) (low _)⟩
      have sp : 0 < Real.sqrt β := Real.sqrt_pos.mpr bp
      have first := (div_lt_iff₀ sp).mp hz
      have square := mul_self_le_mul_self pos.le first.le
      have h : η^2 ≤ (chord z a)^2 * β := by
        rw [← Real.sq_sqrt bp.le,← mul_pow]
        nlinarith
      apply (div_le_iff₀ (by positivity : 0 < 4*β)).mpr
      nlinarith)
  convert res using 1
  ring

end
end YangMillsStarGain
