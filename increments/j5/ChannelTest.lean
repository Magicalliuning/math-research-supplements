import DeficitBlocks
import ChannelEnergy

/-! In the basis adapted to the test, the upper envelope and the same
two edge budgets combine with no limit at zero mass. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Real Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit.U711
open U117 Ray

theorem eval_diag (k l : ℝ) (z : PlaneVec) :
    energy (diagCost k l) z = k*sqLen (fiber z 0) + l*sqLen (fiber z 1) := by
  have he := Zeta2.diagonal_trace (k • (1 : RowOp)) (l • (1 : RowOp)) z
  rw [Zeta2.trace_form,Zeta2.trace_form,Zeta2.trace_form] at he
  have hr := congrArg Complex.re he
  rw [Complex.add_re] at hr
  rw [← small_identity,← small_identity]
  exact hr

theorem eval_test {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {u v : LocalVec} (hu : Pair u v) (k l : ℝ) :
    energy (rev (diagCost k l)) (twoTest p q u v) = k*p + l*q := by
  have he0 : fiber (twoTest p q u v) 0 = (√p : ℝ) • u := by
    funext i
    simp [fiber,twoTest,Zeta2.slice,singleRow]
  have he1 : fiber (twoTest p q u v) 1 = (√q : ℝ) • v := by
    funext i
    simp [fiber,twoTest,Zeta2.slice,singleRow]
  have he (r : ℝ) (hr : 0 ≤ r) (t : LocalVec) (ht : sqLen t = 1) :
      sqLen (√r • t) = r := by
    rw [sqLen_sum]
    simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt hr,← Finset.mul_sum,← sqLen_sum,ht,mul_one]
  rw [diag_rev,eval_diag,he0,he1,he p hp u hu.len.1,he q hq v hu.len.2]

theorem adapted {a b p q : ℝ} {x y : PlaneVec} {u v m n : LocalVec}
    (h : Range a b) (hx : Pair x y) (hw : Pair u v) (hm : Pair m n)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q ≤ p) (hs : p+q = 1) :
    Directional (made a b x y u v) x y a b (twoTest p q m n) := by
  obtain ⟨k,l,_,hkl,hl,hd,hK⟩ := allow_diag hw h hx
  refine ⟨_,hK,?_⟩
  rw [eval_test hp hq hm]
  have hg := clip_range x y
  have ht := strong_price hx (by linarith [h.b0] : 0 ≤ 2*b) h.lim hm hp hq hpq hs
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h.a1)) _)
    (supported h.a1 h.b0 h.lim hg.1 hg.2 hl hkl hd hp hq hs)

#print axioms eval_test
#print axioms adapted
end Qutrit.U711
