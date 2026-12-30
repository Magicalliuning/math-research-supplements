import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push

open Polynomial
namespace CATail

-- n, i, m in the paper are one larger than N, I, M here.
theorem weight (N I M : ℕ) (h : M ≤ I) :
    (N+1).choose (I+1) * (I+1) * I.choose M =
      (N+1) * N.choose M * (N-M).choose (I-M) := by
  rw [← Nat.add_one_mul_choose_eq, Nat.mul_assoc, Nat.choose_mul h, Nat.mul_assoc]

theorem dividesBridge {n i j p : ℕ} (h : i ≤ j)
    (hp : p ∣ n.choose j) : p ∣ n.choose i * (n-i).choose (j-i) := by
  rw [← Nat.choose_mul h]
  exact dvd_mul_of_dvd_left hp _

theorem gap {s i j : ℕ} (a : s ∣ i) (b : s ∣ j) (lt : i < j) :
    i+s ≤ j := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub b a)
  omega

theorem tailBound {s m i j n : ℕ} (mi : m ≤ i) (ij : i < j) (jn : j < n)
    (si : s ∣ i) (sj : s ∣ j) (sn : s ∣ n) : m + 2*s ≤ n := by
  have h := gap si sj ij
  have k := gap sj sn jn
  omega

theorem highExponent (k n : ℕ) (a : Fin k → ℕ)
    (h : k * (n-1) < ∑ i, a i) : ∃ i, n ≤ a i := by
  by_contra typ
  push Not at typ
  have bound : ∑ i, a i ≤ ∑ _i : Fin k, (n-1) :=
    Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (typ i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
  exact Nat.not_le_of_lt h bound

variable {K : Type*} [Field K]

theorem bridgeZero (a b c d : K) (h : a*b=c*d) (ha : a ≠ 0) (hc : c=0) :
    b=0 := by
  rw [hc,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left ha

theorem elimination (f B : K[X]) (d : ℕ) (z : K)
    (h : hasseDeriv d B = 1) :
    (hasseDeriv d (f - (hasseDeriv d f).eval z • B)).eval z = 0 := by
  rw [map_sub,map_smul,h,eval_sub,← C_mul' ,mul_one,eval_C,sub_self]

theorem exceptionalZero (t : K) (h : t*(t-1)=2) : t=2 ∨ t= -1 := by
  have g : (t-2)*(t+1)=0 := by
    calc
      _ = t*(t-1)-2 := by ring
      _ = 0 := by rw [h,sub_self]
  rcases mul_eq_zero.mp g with l | r
  · exact Or.inl (sub_eq_zero.mp l)
  · exact Or.inr (eq_neg_of_add_eq_zero_left r)

theorem exceptionalOther (t : K) (h : t*((t-1)^2-2*(t-1))+2=0) :
    t=2 ∨ t^2-2*t-1=0 := by
  have g : (t-2)*(t^2-2*t-1)=0 := by
    calc
      _ = t*((t-1)^2-2*(t-1))+2 := by ring
      _ = 0 := h
  exact (mul_eq_zero.mp g).imp sub_eq_zero.mp id

theorem unitCase (b z : K) (hz : z=0 ∨ z=1) (hb : z^2-2*z+b=0)
    (two : (2:K) ≠ 0) : 1-(1-2+b) ≠ 0 := by
  rcases hz with h | h
  · rw [h] at hb
    have e : b=0 := by simpa using hb
    rw [e,show (1:K)-(1-2+0)=2 by ring]
    exact two
  · rw [h] at hb
    rw [show 1-(1-2+b) = 1-(1^2-2*1+b) by ring,hb,sub_zero]
    exact one_ne_zero

#print axioms weight
#print axioms dividesBridge
#print axioms gap
#print axioms tailBound
#print axioms highExponent
#print axioms bridgeZero
#print axioms elimination
#print axioms exceptionalZero
#print axioms exceptionalOther
#print axioms unitCase
end CATail
