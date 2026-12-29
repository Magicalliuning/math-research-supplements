import Hessian

/-! Coupling the two complex cross terms at a product zero. A phase
rotation on the second tangent direction separates the two terms. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate
namespace Qutrit.ZeroTest
open U117 U126
variable {I J : Type} [Fintype I] [Fintype J]

theorem sum_cross {W : Bi I J} (hw : BlockPositive W) {a : I → ℂ} {b : J → ℂ} (u : I → ℂ) (v : J → ℂ)
    (hz : energy W (ket a b) = 0) :
    ‖evalC W (ket u v) (ket a b) + evalC W (ket u b) (ket a v)‖^2 ≤
      energy W (ket u b) * energy W (ket a v) := by
  apply scalar_cs (hw.2 u b) (hw.2 a v)
  intro z
  have hh := second_order hw (z • u) v hz
  rw [ket_first,ket_first,expansion_energy hw.1,form_first] at hh
  rw [mul_add (conj z),Complex.add_re]
  linarith only [hh]

theorem other_phase (W : Bi I J) (v : ProdKet I J) :
    energy W (Complex.I • v) = energy W v := by
  change (evalC W _ _).re = (evalC W _ _).re
  rw [form_first,form_second,← mul_assoc,Complex.conj_I,neg_mul,Complex.I_mul_I,
    neg_neg,one_mul]

theorem diff_cross {W : Bi I J} (hw : BlockPositive W) {a : I → ℂ} {b : J → ℂ} (u : I → ℂ) (v : J → ℂ)
    (hz : energy W (ket a b) = 0) :
    ‖evalC W (ket u v) (ket a b) - evalC W (ket u b) (ket a v)‖^2 ≤
      energy W (ket u b) * energy W (ket a v) := by
  have hh := sum_cross hw u (Complex.I • v) hz
  rw [ket_second,ket_second,form_first,form_second,other_phase,Complex.conj_I] at hh
  have he (x y : ℂ) : -Complex.I * x + Complex.I * y = -Complex.I * (x-y) := by ring
  rwa [he,norm_mul,norm_neg,Complex.norm_I,one_mul] at hh

theorem hessian_bound {W : Bi I J} (hw : BlockPositive W) {a : I → ℂ} {b : J → ℂ} (u : I → ℂ) (v : J → ℂ)
    (hz : energy W (ket a b) = 0) :
    ‖evalC W (ket u v) (ket a b)‖^2 + ‖evalC W (ket u b) (ket a v)‖^2 ≤
      energy W (ket u b) * energy W (ket a v) := by
  have he (x y : ℂ) : ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  linarith only [he (evalC W (ket u v) (ket a b)) (evalC W (ket u b) (ket a v)),
    sum_cross hw u v hz,diff_cross hw u v hz]

theorem rev_eval (W : Bi I J) (a u : I → ℂ) (b v : J → ℂ) :
    evalC (revA W) (ket (star u) v) (ket (star a) b) = evalC W (ket a v) (ket u b) := by
  simp only [evalC,ket,revA,of_apply,mulVec,dotProduct,Fintype.sum_prod_type,
    Pi.star_apply,star_mul,star_star,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem simultaneous {W : Bi I J} (hw : BlockPositive W) {a : I → ℂ} {b : J → ℂ} (u : I → ℂ) (v : J → ℂ)
    (hz : energy W (ket a b) = 0) :
    ‖evalC W (ket u v) (ket a b)‖^2 +
      ‖evalC (revA W) (ket (star u) v) (ket (star a) b)‖^2 ≤
      energy W (ket u b) * energy W (ket a v) := by
  rw [rev_eval,eval_swap hw.1 (ket a v) (ket u b),RCLike.norm_conj]
  exact hessian_bound hw u v hz

#print axioms sum_cross
#print axioms diff_cross
#print axioms hessian_bound
#print axioms simultaneous
end Qutrit.ZeroTest
