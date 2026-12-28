import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Phase28
variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]
open Finset
theorem chain (f g : I → K) (a : I)
    (hf : f a=1) (hg : ∀ i, g i = (if i=a then 2 else 0) - (f i)^3) :
    (∀ i, g i^2=f i*f i^5) ∧
    (∑ i, f i*g i) = 2 - ∑ i, f i^4 := by
  constructor
  · intro i
    rw [hg]
    by_cases hi : i=a
    · rw [if_pos hi,hi,hf]; ring
    · rw [if_neg hi]; ring
  · have hh : ∀ i, f i*g i = (if i=a then (2:K) else 0) - (f i)^4 := by
      intro i
      rw [hg]
      by_cases hi : i=a
      · rw [if_pos hi,hi,hf]; ring
      · rw [if_neg hi]; ring
    simp_rw [hh]
    rw [sum_sub_distrib]
    simp

theorem third_sum (g h : I → K) (a : I)
    (hr : ∀ i, h i = (if i=a then 2 else 0) - (g i)^3)
    (hz : ∑ i, h i = 0) : (∑ i, g i^3) = 2 := by
  simp_rw [hr] at hz
  rw [sum_sub_distrib] at hz
  have hh : (∑ i : I, if i=a then (2:K) else 0) = 2 := by simp
  rw [hh] at hz
  exact (sub_eq_zero.mp hz).symm

omit [DecidableEq I] in
theorem reciprocal_sum (f g : I → K) (neg : I → I)
    (hr : ∀ i, f i * f (neg i) = 1)
    (hh : ∀ i, g i^2=f i*f i^5)
    (hg : ∑ i, g i^2=0)
    (ht : ∑ i, (f (neg i)-f i)*f i^5=0) :
    ∑ i, f i^4=0 := by
  have he : ∀ i, (f (neg i)-f i)*f i^5 = f i^4-g i^2 := by
    intro i
    rw [hh]
    calc
      _ = (f i * f (neg i))*f i^4-f i*f i^5 := by ring
      _ = _ := by rw [hr,one_mul]
  simp_rw [he] at ht
  rw [sum_sub_distrib,hg,sub_zero] at ht
  exact ht

theorem slot_budget (a b h k : ℕ) (ha : a≤4) (hb : b≤4)
    (hd : 12≤a+b+h+k) (hc : a+b+2*(h+k)≤16) :
    a=4 ∧ b=4 ∧ h+k=4 := by omega

theorem high_variables (h k : ℕ) (hc : h+k=4)
    (hh : 2*h≤4) (hk : 2*k≤4) : h=2 ∧ k=2 := by omega

theorem slice_kernel (w x y z C : K) (hc : C≠0)
    (hx : x*C=0) (hy : y*C=0) (hz : z*C=0) :
    (w,x,y,z)=(w,0,0,0) := by
  rw [(mul_eq_zero.mp hx).resolve_right hc,
      (mul_eq_zero.mp hy).resolve_right hc,(mul_eq_zero.mp hz).resolve_right hc]

theorem high_symbol (a b c d e f : K) :
    2*(a+b+c+d+e+f)-(a+b+c)^2 =
    (2*a-a^2)+(2*b-b^2)+(2*c-c^2)+2*(d-a*b)+2*(e-a*c)+2*(f-b*c) := by ring

end Phase28
#print axioms Phase28.chain
#print axioms Phase28.third_sum
#print axioms Phase28.reciprocal_sum
#print axioms Phase28.slot_budget
#print axioms Phase28.high_variables
#print axioms Phase28.slice_kernel
#print axioms Phase28.high_symbol
