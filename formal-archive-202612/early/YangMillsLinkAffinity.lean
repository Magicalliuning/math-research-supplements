import YangMillsWilsonPivot
import YangMillsBareSkeleton
import Mathlib.Tactic

/-! A right-translation Hellinger bound for the original one-link Wilson density. -/
namespace YangMillsLinkAffinity
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPlaquette YangMillsWilsonPivot YangMillsWilsonLink YangMillsCycle
open YangMillsLinkDensity YangMillsWilsonConditional YangMillsCut YangMillsResponse
open MeasureTheory Filter
open scoped BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private theorem penalty_conjugate (u h : g.image) : penalty (u*h*u⁻¹) = penalty h := by
  unfold penalty
  change 1-(u.val.val*h.val.val*(u⁻¹).val.val).trace.re / _ = _
  rw [Matrix.trace_mul_cycle]
  have hu : (u⁻¹).val.val*u.val.val=1 := congrArg (fun z : g.image => z.val.val) (inv_mul_cancel u)
  rw [hu,one_mul]

theorem right_action_pair (hl : 1 < l.val) (U : Configuration g l) (e : Edge l) (u h : g.image) :
    actionOnLink U e (u*h)+actionOnLink U e (u*h⁻¹)-2*actionOnLink U e u ≤ 12*penalty h := by
  have z := action_pair hl U e (u*h*u⁻¹) u
  rw [penalty_conjugate] at z
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,
    inv_mul_cancel,mul_one] using z

private theorem half_density {a b x k z : ℝ} (hz : 0 ≤ z)
    (h : 2*x-k ≤ a+b) :
    Real.exp (-k/2)*(Real.exp x/z) ≤ Real.sqrt ((Real.exp a/z)*(Real.exp b/z)) := by
  have ex : Real.exp (-k/2)*Real.exp x ≤ Real.sqrt (Real.exp a*Real.exp b) := by
    apply Real.le_sqrt_of_sq_le
    simp only [sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [div_mul_div_comm,Real.sqrt_div (by positivity),Real.sqrt_mul_self hz]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ex hz

theorem midpoint_affinity (hl : 1 < l.val) (C : WilsonFamily g) (U : Configuration g l)
    (e : Edge l) {β : ℝ} (hb : 0 ≤ β) (u h : g.image) :
    Real.exp (-6*β*penalty h)*conditional C U e β u ≤
      Real.sqrt (conditional C U e β (u*h) * conditional C U e β (u*h⁻¹)) := by
  have bound := mul_le_mul_of_nonneg_left (right_action_pair hl U e u h) hb
  unfold conditional density
  rw [show -6*β*penalty h = -(12*β*penalty h)/2 by ring]
  apply half_density (integral_nonneg fun z => (Real.exp_pos _).le)
  unfold logWeight
  unfold penalty at bound ⊢
  linarith

/-- Integrating the paired estimate costs no volume prefactor. The two density
arguments differ by the right shift h squared. -/
theorem integrated_affinity (hl : 1 < l.val) (C : WilsonFamily g) (U : Configuration g l)
    (e : Edge l) {β : ℝ} (hb : 0 ≤ β) (h : g.image) :
    Real.exp (-6*β*penalty h) ≤ ∫ u, Real.sqrt
      (conditional C U e β (u*h) * conditional C U e β (u*h⁻¹)) ∂C.haar := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have cr := conditional_cont C U e β
  have hi := integral_mono ((compact_int _ cr).const_mul (Real.exp (-6*β*penalty h)))
    (compact_int C.haar (Real.continuous_sqrt.comp ((cr.comp (continuous_mul_const h)).mul
      (cr.comp (continuous_mul_const h⁻¹))))) (fun u => midpoint_affinity hl C U e hb u h)
  simpa only [integral_const_mul,conditional_one,mul_one,Function.comp_apply,Pi.mul_apply] using hi

/-- The integral Cauchy-Schwarz step, with no dependence on minimum density. -/
theorem affinity_variance {a d v : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (h : a*d ≤ 2*Real.sqrt v) : a^2*d^2 ≤ 4*v := by
  have hs := mul_self_le_mul_self (mul_nonneg ha hd) h
  nlinarith [Real.sq_sqrt hv,show a^2*d^2=(a*d)*(a*d) by ring]

end
end YangMillsLinkAffinity
