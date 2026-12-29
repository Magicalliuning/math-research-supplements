import Rays
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

theorem unit_trace {v : Vec} (hv : star v ⬝ᵥ v = 1) : (ket v).trace = 1 := by
  simpa [ket,Matrix.trace,dotProduct,vecMulVec,mul_comm] using hv

theorem zero_energy {W : Op} (hh : W.IsHermitian) (h : purity W ≤ 0) : W = 0 := by
  rw [purity_eq hh,norm_unroll] at h
  have hn (i j : Idx) : 0 ≤ ‖W i j‖ ^ 2 := sq_nonneg _
  ext i j
  have h1 := Finset.single_le_sum (f:=fun l => ‖W i l‖^2) (fun l _ => hn i l)
    (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f:=fun k => ∑ l, ‖W k l‖^2)
    (fun k _ => Finset.sum_nonneg (fun l _ => hn k l)) (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h1.trans (h2.trans h)) (hn i j)))

theorem pure_forced {Y : Op} (h : Normal Y) {v : Vec} (hv : star v ⬝ᵥ v = 1)
    {L : ℝ} (he : Y *ᵥ v = (L:ℂ) • v) (hl : 1 ≤ L) : Y = ket v := by
  apply sub_eq_zero.mp
  apply zero_energy (h.1.1.sub (ket_pos v).isHermitian)
  have ht : (Y*ket v).trace = (L:ℂ) := by
    rw [trace_form,he,dotProduct_smul,hv,smul_eq_mul,mul_one]
  have hs : ket v*ket v=ket v := by
    rw [ket_square (a:=1) (by simpa using hv),one_smul]
  rw [purity,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul]
  simp only [trace_sub,trace_mul_comm (ket v) Y,hs,ht,unit_trace hv,Complex.sub_re,
    Complex.ofReal_re,Complex.one_re]
  have hh := trace_normal h
  unfold purity at hh
  linarith only [hl,hh]

def purePT (a : Shape) := rowPT (ket (diagv a))
def PureUpper (k : ℕ) (t : ℝ) : Prop :=
  ∀ Q : Op, Proj k Q → ∀ a : Shape, ShapeOK a → (purePT a * Q).trace.re ≤ 1+t⁻¹

theorem upper_from {k : ℕ} {t : ℝ} (ht : 0 < t) (hb : ScalarBound k t) : PureUpper k t := by
  intro Q hq a ha
  have h := bound_projection hq.1 hq.2.1
    (show Q.trace.re = (k:ℝ) by rw [hq.2.2,Complex.natCast_re]) ht.le hb (diagv a)
  rw [diagv_norm ha,Complex.one_re,mul_one] at h
  rw [purePT,pt_bilinear,trace_mul_comm,trace_form]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_one,mul_inv_cancel₀ ht.ne',add_comm t]
  exact h

theorem upper4 : PureUpper 5 t4 := by
  apply upper_from (by linarith [t4_pos])
  norm_num
  exact Weights.s4 (by linarith [t4_pos]) le_rfl
theorem upper5 : PureUpper 4 t5 := by
  apply upper_from (by linarith [t5_pos])
  norm_num
  exact Weights.s5 (by linarith [t5_pos]) le_rfl

theorem critical_lt {k : ℕ} {W Q : Op} {a : Shape} {L t : ℝ}
    (ha : ShapeOK a) (hp : Angular k W Q a L) (h : PureUpper k t)
    (ht : 1+t⁻¹ < (W*Q).trace.re) : L < 1 := by
  by_contra! hl
  have he := pure_forced (normal_pt ⟨hp.block,hp.trace⟩) (diagv_norm ha) hp.eigen hl
  have hw : W = purePT a := by rw [purePT,← he,pt_involutive]
  rw [hw] at ht
  exact (h _ hp.proj a ha).not_gt ht


end
end Wave.Edge

#print axioms Wave.Edge.critical_lt
