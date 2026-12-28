import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat

open Polynomial
namespace CAOffset

variable {K : Type*} [Field K]

theorem insideRow (d : ℕ) (hd : (d : K) = 0) (t : K) :
    (d : K)*t-1 ≠ 0 := by simp [hd]

theorem residueAtZero (q : ℕ) (u : K) (hu : u ≠ 0) :
    ((0:K)-1)^q * (0+u) ≠ 0 := by simp [hu]

theorem unitTransfer (J d M x r : K) (hj : J ≠ 0) (hd : d ≠ 0)
    (hm : M ≠ 0) (h : M*d*J = -x*r) : r ≠ 0 := by
  intro e
  rw [e,mul_zero] at h
  exact (mul_ne_zero (mul_ne_zero hm hd) hj) h

theorem constantAtOne (d a b : K) (h : b=(d-1)*a) :
    b+a*(1-d)=0 := by rw [h];ring

theorem linearCorrection (d : ℕ) (a : K) :
    hasseDeriv d ((monomial (d+1) a : K[X]) -
      monomial d ((d+1:ℕ) * a)) =
      monomial 1 (((d+1:ℕ) : K)*a) - monomial 0 (((d+1:ℕ) : K)*a) := by
  rw [map_sub,hasseDeriv_monomial,hasseDeriv_monomial]
  simp [Nat.choose_succ_self_right]

theorem exactGap (e u r : ℚ) (h : e+u=r) (unit : u=0) :
    r=e := by linarith

theorem quotientStep (x y z a : K) :
    (x+a*z)*(y+a)-(x*y) = a*(x+y*z+a*z) := by ring

theorem offsetFour :
    (4/5 + 6*27*(1/3+1/4) + 8*9*(1/2+1/3+1/4) +
      9*(1+1/2+1/3+1/4) : ℚ) = 3841/20 := by norm_num

#print axioms insideRow
#print axioms residueAtZero
#print axioms unitTransfer
#print axioms constantAtOne
#print axioms linearCorrection
#print axioms exactGap
#print axioms quotientStep
#print axioms offsetFour
end CAOffset
