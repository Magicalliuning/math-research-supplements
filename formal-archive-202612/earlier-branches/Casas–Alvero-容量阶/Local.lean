import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

namespace CADigits

-- Choosing the derivative terms in two orders in (5).
theorem rowWeight (n h i : ℕ) (hi : i ≤ h) (hh : h ≤ n) :
    n.choose i * (n-i).choose (n-h) = n.choose h * h.choose i := by
  rw [Nat.choose_mul hi, ← Nat.choose_symm (show n-h ≤ n-i by omega)]
  congr 2
  omega

theorem adjacentWeight (d l : ℕ) (hl : 1 ≤ l) :
    d.choose l * l = d * (d-1).choose (l-1) := by
  simpa only [Nat.choose_one_right] using Nat.choose_mul (n:=d) hl

theorem digitGap (t p c : ℕ) (hp : 0 < p) (he : t % p = c) (ht : c < t) :
    p + c ≤ t := by
  have H := Nat.mod_add_div t p
  have ha : 1 ≤ t / p := by
    apply Nat.div_pos _ hp
    by_contra! htp
    rw [Nat.mod_eq_of_lt htp] at he
    omega
  have := Nat.mul_le_mul_left p ha
  omega

theorem tailWeight (t c v : ℚ) (hc : 0 ≤ c) (ht : t < v) : t < v + c := by
  linarith

theorem offGrid (d a t j e : ℚ) (hd : d=a+t) (hj : j<a) (he : d ≤ e+j) :
    t<e := by linarith

theorem ballInequality (D n K r S t : ℚ) (h : (K-(n-D))*r ≤ S) (bound : S ≤ t) :
    (D-n+K)*r ≤ t := by linear_combination h + bound

theorem multBound (n K m : ℕ) (h : K ≤ n-m) (hm : m ≤ n) :
    m ≤ n-K := by omega

theorem nonzeroMark {F : Type*} [Field F] (x : F) (c : ℕ)
    (h : x*x^c = 0) : x = 0 := by
  by_contra hx
  exact mul_ne_zero hx (pow_ne_zero _ hx) h

theorem capacityRoot {F : Type*} [Field F] (x f z : F) (a : ℕ)
    (h : x^a*f = 0) (hx : x ≠ 0) (hz : z = f) : z = 0 := by
  rw [hz]
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx)

theorem quadraticMark {F : Type*} [Field F] (x z : F) :
    x*(x^2 - 2*x*x + (2*x*z-z^2)) = -x*(x-z)^2 := by ring

theorem quadraticDichotomy {F : Type*} [Field F] (x z : F)
    (h : x*(x^2-2*x*x + (2*x*z-z^2)) = 0) : x = 0 ∨ x = z := by
  rw [quadraticMark] at h
  rcases mul_eq_zero.mp h with a|b
  · exact Or.inl (neg_eq_zero.mp a)
  · exact Or.inr (sub_eq_zero.mp (by
      by_contra hn
      exact pow_ne_zero 2 hn b))

theorem thirdDirections {F : Type*} [Field F] (x : F)
    (h : x*(x^2-1)=0) : x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [show x^2-1=(x-1)*(x-(-1)) by ring] at h
  simpa only [mul_eq_zero, sub_eq_zero] using h

def lastThree (x y : ℤ) : ℤ :=
  6*(-x)+9*(2*x-1)+2*(-y^3+3*x*y^2-3*(2*x-1)*y)

theorem thirdValues : lastThree 1 0 = 3 ∧ lastThree 1 1 = 1 ∧
    lastThree 0 0 = -9 ∧ lastThree 0 1 = -5 ∧ lastThree 0 (-1) = -13 := by
  decide

theorem doubleZeros (X : ℚ) :
    72*(1-X + X*(X-1)/2 - X*(X-1)*(X-2)/6 +
      10*X*(X-1)*(X-2)*(X-3)*(X-4)*(X-5)/720)
      = (X-1)^2*(X-2)^2*(X-3)*(X-6) := by ring

theorem falseRootAtZero {F : Type*} [Field F] (b : F) (n : ℕ) (hn : n ≠ 0) :
    0-(0:F)^n*b = 0 := by rw [zero_pow hn,zero_mul,sub_self]

theorem deletionAtUnit {F : Type*} [Field F] (x N : F) (m : ℕ)
    (hx : x^m=1) (hn : N ≠ 1) : N*x^m-1 ≠ 0 := by
  rw [hx,mul_one]
  exact sub_ne_zero.mpr hn

theorem oldFamily {F : Type*} [Field F] (x l : F) (a k j : ℕ)
    (ha : a ≠ 0) (hl : l ≠ 0) (h : x^k*(x^j-1)=0) :
    x^a*(x^j-1)+l ≠ 0 := by
  by_cases hx : x=0
  · rw [hx,zero_pow ha,zero_mul,zero_add]
    exact hl
  · rw [(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx),mul_zero,zero_add]
    exact hl

end CADigits

#print axioms CADigits.rowWeight
#print axioms CADigits.adjacentWeight
#print axioms CADigits.digitGap
#print axioms CADigits.tailWeight
#print axioms CADigits.offGrid
#print axioms CADigits.ballInequality
#print axioms CADigits.multBound
#print axioms CADigits.nonzeroMark
#print axioms CADigits.capacityRoot
#print axioms CADigits.quadraticMark
#print axioms CADigits.quadraticDichotomy
#print axioms CADigits.thirdDirections
#print axioms CADigits.thirdValues
#print axioms CADigits.doubleZeros
#print axioms CADigits.falseRootAtZero
#print axioms CADigits.deletionAtUnit
#print axioms CADigits.oldFamily
