import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R3
import RightHalfPlane

/-!
# Conditional consequences for the two Hasse–Weil statements

The imported proof of analyticity on the convergence half-plane is the
previously merged Left to Solve proof of R1.H1. R1 supplies transport of
the L-function across field isomorphisms. Neither input asserts continuation
to the whole plane.
-/

namespace TwoPrime

open OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R3
open Complex Polynomial Filter Topology

variable {K : Type*} [Field K] [NumberField K]

/-- One corrected product already suffices for the meromorphic question. -/
theorem meromorphic_of_first (h : H1) (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ L, HasseWeil.HasMeromorphicContinuation E L := by
  have : Small.{0} K := Small.mk' (Module.finBasis ℚ K).equivFun.toEquiv
  have : NumberField (Shrink.{0} K) := NumberField.of_ringEquiv _ _ (Shrink.ringEquiv K).symm
  let W := E.map ((Shrink.ringEquiv K).symm : K →+* Shrink.{0} K)
  have hW : W.LSeries = E.LSeries := by
    funext s
    show LSeries _ s = LSeries _ s
    unfold W
    rw [OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1.LFunction_map
      (Shrink.ringEquiv K).symm E E.isUnit_Δ.ne_zero]
  obtain ⟨D, B, A, hA, hD, _, he⟩ := h _ W
  let u (s : ℂ) := exp (-s * (Real.log 2 : ℂ))
  let M (s : ℂ) := B.eval (u s) * A s / D.eval (u s)
  have dp (P : ℂ[X]) : Differentiable ℂ (fun s => P.eval (u s)) :=
    P.differentiable.comp ((differentiable_id.neg.mul_const (Real.log 2 : ℂ)).cexp)
  have dN : Differentiable ℂ (fun s => B.eval (u s) * A s) := (dp B).mul hA
  refine ⟨M, fun s => ((dN.analyticAt s).meromorphicAt).div
    (((dp D).analyticAt s).meromorphicAt), fun s hs => ?_⟩
  have hm : AnalyticOnNhd ℂ M {z | (3/2 : ℝ) < z.re} := by
    intro z hz
    exact (dN.analyticAt z).div ((dp D).analyticAt z) (hD z (lt_trans (by norm_num) hz))
  have eq : M =ᶠ[𝓝 (3 : ℂ)] W.LSeries := by
    have h3 : (3 : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} := by norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h3] with z hz
    exact (div_eq_iff (hD z (lt_trans (by norm_num) hz))).2
      ((he z hz).symm.trans (mul_comm _ _))
  rw [← hW]
  exact hm.eqOn_of_preconnected_of_eventuallyEq (OMA.solution _ W)
    (convex_halfSpace_re_gt (3/2 : ℝ)).isPreconnected
    (show (3 : ℂ) ∈ {z : ℂ | (3/2 : ℝ) < z.re} by norm_num) eq hs

/-- The two corrected products suffice for analytic continuation. -/
theorem analytic_of_both (h : H1) (k : H2) (E : WeierstrassCurve K) [E.IsElliptic] :
    ∃ L, HasseWeil.HasAnalyticContinuation E L :=
  OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1.main OMA.solution
    (OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R3.main h k) E

end TwoPrime

#check @TwoPrime.analytic_of_both
#check @TwoPrime.meromorphic_of_first
#print axioms OMA.solution
#print axioms TwoPrime.analytic_of_both
#print axioms TwoPrime.meromorphic_of_first
