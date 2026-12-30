import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Local algebra for the six-class reduction. No global OMA theorem is asserted. -/
namespace CASecond
open Polynomial
variable {K : Type*} [Field K]

theorem penultimate {P : K[X]} (hm : P.Monic) {k : ℕ} (hd : P.natDegree = k+1) :
    P.hasseDeriv k = C (↑(k+1) : K) * X + C P.nextCoeff := by
  have hlin : (P.hasseDeriv k).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le P k).trans (by omega)
  have hc : P.coeff (k+1) = 1 := hd ▸ hm.coeff_natDegree
  rw [eq_X_add_C_of_natDegree_le_one hlin]
  simp only [hasseDeriv_coeff, Nat.add_comm 1 k, Nat.choose_succ_self_right, hc,
    mul_one, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  rw [nextCoeff_of_natDegree_pos (by omega), hd, Nat.add_sub_cancel]

theorem twoPoint (a b : K) (hne : a ≠ b) (m n : ℕ)
    (hm : (m : K) ≠ 0) (hn : (n : K) ≠ 0) :
    let P := (X - C a)^m * (X - C b)^n
    ∀ t : K, P.eval t = 0 → (P.hasseDeriv (m+n-1)).eval t ≠ 0 := by
  intro P t ht hder
  have ha := (monic_X_sub_C a).pow m
  have hb := (monic_X_sub_C b).pow n
  have hm' : m ≠ 0 := by intro e; exact hm (by simp [e])
  have hdeg : P.natDegree = m+n := by
    simp [P, natDegree_mul ha.ne_zero hb.ne_zero, natDegree_pow]
  have c : P.nextCoeff = -((m : K)*a + (n : K)*b) := by
    dsimp [P]
    rw [ha.nextCoeff_mul hb, (monic_X_sub_C a).nextCoeff_pow, (monic_X_sub_C b).nextCoeff_pow]
    simp [nextCoeff_X_sub_C, nsmul_eq_mul, add_comm]
  have hlin := penultimate (ha.mul hb) (show P.natDegree = m+n-1+1 by omega)
  rw [show m+n-1+1 = m+n by omega] at hlin
  change (P.hasseDeriv _).eval t = 0 at hder
  rw [hlin,c,eval_add,eval_mul,eval_C,eval_C,eval_X,Nat.cast_add] at hder
  have rt : (t-a)^m * (t-b)^n = 0 := by simpa [P] using ht
  rcases mul_eq_zero.mp rt with h | h
  · have e := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    rw [e] at hder
    exact mul_ne_zero hn (sub_ne_zero.mpr hne) (by linear_combination hder)
  · have e := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
    rw [e] at hder
    exact mul_ne_zero hm (sub_ne_zero.mpr hne) (by linear_combination -hder)

theorem pentagonTen (x q m : K) (hq : q ≠ 0) (hx : x^5 = -q)
    (ht : (m-1)*q = 252*x^5) : m+251 = 0 := by
  have h : (m+251)*q = 0 := by linear_combination ht + 252*hx
  exact (mul_eq_zero.mp h).resolve_right hq

theorem pentagonFifteen (m : K) (hm : m+251 = 0)
    (h : 6*1001*m + (m-1)*(m-2) = 0) : (240625 : K)*6 = 0 := by
  linear_combination (m+5752)*hm - h

theorem factorization : (240625 : ℕ) = 5^5*7*11 ∧ (253 : ℕ) = 11*23 := by decide

theorem innerMoments (a b x n : K) (h1 : a + b*x = 0)
    (h2 : a + b*x^2 = n*(n-1)) : a*(1-x) = n*(n-1) := by
  linear_combination h2 - x*h1

theorem forbiddenValue (a b x n : K) (hx : x = 1-n)
    (h1 : a + b*x = 0) (h2 : a + b*x^2 = n*(n-1))
    (h0 : n ≠ 0) (h : x ≠ 0) : n-a-b = 0 := by
  have ha : a = n-1 := by
    have t : (a-(n-1))*n = 0 := by linear_combination innerMoments a b x n h1 h2 + a*hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right h0)
  have hb : b = 1 := by
    have t : (b-1)*x = 0 := by linear_combination h1 - ha - hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right h)
  rw [ha,hb]
  ring

theorem fourConic (a b c x y s : K) (h1 : a + b*x + c*y = 0)
    (h2 : a+b*x^2+c*y^2 = s) :
    b*(b+c)*x^2 + 2*a*b*x + a*(a+c) - c*s = 0 := by
  linear_combination c*h2 + (a+b*x-c*y)*h1

theorem meanPolynomial (h : K) :
    72*(1-h) + 36*h*(h-1) - 12*h*(h-1)*(h-2) +
      h*(h-1)*(h-2)*(h-3)*(h-4)*(h-5) =
      (h-1)^2*(h-2)^2*(h-3)*(h-6) := by ring

theorem classBound (s r d e : ℕ) (hr : r*d < e)
    (hs : e ≤ (s-1)*d) : r+3 ≤ s+1 := by
  by_contra h
  have t := Nat.mul_le_mul_right d (show s-1 ≤ r by omega)
  omega

theorem ramificationBound (r d e : ℕ) (hd : 0 < d) (h : r*d < e) : r < e := by
  have hle := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hd)
  rw [Nat.mul_one] at hle
  omega

#print axioms meanPolynomial
#print axioms classBound
#print axioms ramificationBound
#print axioms penultimate
#print axioms twoPoint
#print axioms pentagonTen
#print axioms pentagonFifteen
#print axioms factorization
#print axioms innerMoments
#print axioms forbiddenValue
#print axioms fourConic

theorem branchThreeDerivatives (q : K) :
    6 + 3*(-56 : K) + 2*q + (55-q) = q-107 ∧
    (q-107)+(55-q) = -52 := by
  constructor <;> ring

theorem branchThreeOpposite (q m n : K) (h13 : (13 : K) = 0)
    (hne : (55 : K)-q ≠ 0) (he : m*(55-q) = n*(q-107)) : m+n=0 := by
  have h : (m+n)*(55-q) = 0 := by linear_combination he - 4*n*h13
  exact (mul_eq_zero.mp h).resolve_right hne

theorem branchThreeWeights (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : m+n+4 ≤ 13) : 0 < m+n ∧ m+n ≤ 9 ∧ ¬13 ∣ m+n := by
  omega

#print axioms branchThreeDerivatives
#print axioms branchThreeOpposite
#print axioms branchThreeWeights
end CASecond
