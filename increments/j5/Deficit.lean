import CostCone
import BudgetPhysical
/-! Weighted sum of two orthogonal pure projectors, for either the
two-row plane or the single distinguished row. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit.U711
open U117
variable {I : Type} [Fintype I]

structure Pair (x y : I → ℂ) : Prop where
  first : star x ⬝ᵥ x = 1
  second : star y ⬝ᵥ y = 1
  orth : star x ⬝ᵥ y = 0

def mark2 (A B : ℝ) (x y : I → ℂ) := A • mark x + B • mark y

theorem Pair.reverse {x y : I → ℂ} (h : Pair x y) : star y ⬝ᵥ x = 0 := by
  rw [Matrix.star_dotProduct y x,h.orth,star_zero]

theorem Pair.len {x y : I → ℂ} (h : Pair x y) : sqLen x = 1 ∧ sqLen y = 1 := by
  have hx := h.first
  have hy := h.second
  rw [sqLen_dot] at hx hy
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩

theorem mark2_pos {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (x y : I → ℂ) :
    (mark2 A B x y).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).smul ha).add ((posSemidef_vecMulVec_self_star _).smul hb)

theorem mark2_energy (A B : ℝ) (x y z : I → ℂ) : energy (mark2 A B x y) z =
    A * ‖star x ⬝ᵥ z‖^2 + B * ‖star y ⬝ᵥ z‖^2 := by
  rw [mark2,energy_add,energy_scale,energy_scale,mark_energy,mark_energy]

theorem Pair.weighted_square {x y : I → ℂ} (h : Pair x y) (A B : ℝ) :
    mark2 A B x y * mark2 A B x y = mark2 (A^2) (B^2) x y := by
  simp [mark2,mark,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    vecMulVec_mul_vecMulVec,h.first,h.second,h.orth,h.reverse,smul_smul,sq]

theorem Pair.frob {x y : I → ℂ} (h : Pair x y) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ‖mark2 A B x y‖^2 = A^2+B^2 := by
  have he := gram_trace (mark2 A B x y)
  rw [(mark2_pos ha hb x y).1.eq,h.weighted_square] at he
  have ht := congrArg Complex.re he
  rw [mark2,trace_add,trace_smul,trace_smul,Complex.add_re,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,mark_trace,mark_trace,h.len.1,h.len.2,
    Complex.ofReal_re,mul_one,mul_one] at ht
  exact ht.symm

variable [DecidableEq I]
theorem Pair.bessel {x y : I → ℂ} (h : Pair x y) (z : I → ℂ) :
    ‖star x ⬝ᵥ z‖^2 + ‖star y ⬝ᵥ z‖^2 ≤ sqLen z := by
  have he := Ray.pair_idem (show x ∈ Ray.unitSet I from h.len.1)
    (show y ∈ Ray.unitSet I from h.len.2) h.orth
  have hh : (mark x+mark y).IsHermitian :=
    (posSemidef_vecMulVec_self_star x).1.add (posSemidef_vecMulVec_self_star y).1
  have hp := Zeta2.projection_complement hh he
  have hz := energy_nonneg hp z
  rw [energy_sub,energy_add,mark_energy,mark_energy,energy,one_mulVec,sqLen_dot,Complex.ofReal_re] at hz
  exact sub_nonneg.mp hz

theorem Pair.bound {x y : I → ℂ} (h : Pair x y) {A B : ℝ} (hb : 0 ≤ B) (hab : B ≤ A) :
    (A • (1 : SqM I) - mark2 A B x y).PosSemidef := by
  apply psd_of_energy ((isHermitian_one.smul (by rfl)).sub
    (mark2_pos (hb.trans hab) hb x y).1)
  intro z
  rw [energy_sub,energy_scale,mark2_energy,energy,one_mulVec,sqLen_dot,Complex.ofReal_re]
  linarith only [mul_le_mul_of_nonneg_left (h.bessel z) (hb.trans hab),
    mul_le_mul_of_nonneg_right hab (sq_nonneg ‖star y ⬝ᵥ z‖)]

#print axioms Pair.frob
#print axioms Pair.bessel
#print axioms Pair.bound
end Qutrit.U711
