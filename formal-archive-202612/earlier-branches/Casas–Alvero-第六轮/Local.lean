import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CAWronskian
open Finset

-- Twice the local order estimate. The selected derivative rows are distinct.
theorem distinctRows (s : Finset ℤ) (r : ℤ) (b : ∀ x ∈ s, x ≤ r) :
    2 * (∑ x ∈ s, x) ≤ (s.card:ℤ) * (2*r+1-s.card) := by
  induction s using Finset.induction_on_max generalizing r with
  | empty => simp
  | insert a s ha ih =>
    have ne : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have bm : ∀ x ∈ s, x ≤ r-1 := by
      intro x hx
      have le := b a (mem_insert_self a s)
      have lt := ha x hx
      omega
    have h := ih (r-1) bm
    have le := b a (mem_insert_self a s)
    rw [sum_insert ne, card_insert_of_notMem ne, Nat.cast_add, Nat.cast_one]
    linarith

def pair (t : ℤ) := t*(t-1)
def cost (r t ord : ℤ) := 2*ord-2*r*t+pair t

theorem rowContribution (s : Finset ℤ) (r A B : ℤ)
    (b : ∀ x ∈ s, x ≤ r) (e : A - (∑ x ∈ s, x) ≤ B) :
    cost r s.card A ≤ 2*B := by
  unfold cost pair
  linarith [distinctRows s r b]

theorem includeFirst (r t A μ W : ℤ)
    (h₁ : cost r t A ≤ W) (h₂ : cost r (t+1) (A+μ) ≤ W) :
    cost r t A + 2*max (μ+t-r) 0 ≤ W := by
  unfold cost pair at *
  rcases le_total (μ+t-r) 0 with e|e
  · rw [max_eq_right e]
    linarith
  · rw [max_eq_left e]
    linarith

theorem degreeBalance (r n s G E C H m : ℤ)
    (h : 2*(G+E)-2*r*r+C+2*H ≤ 2*(n+s-r)-pair (r+1))
    (sumEnds : G = s+n-m) :
    2*E+C+2*H ≤ 2*(m-r)+pair r := by
  unfold pair at *
  linarith

theorem centreBalance (m e r u : ℤ) :
    pair u+2*max (m+e+u-r) 0 - 2*(m-r) =
      pair (u+1)+2*e+2*max (r-u-m-e) 0 := by
  unfold pair
  rcases le_total (m+e+u-r) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by omega : 0 ≤ r-u-m-e)]
    ring
  · rw [max_eq_left h,max_eq_right (by omega : r-u-m-e ≤ 0)]
    ring

theorem multiplicity (r μ t L : ℤ) (hL : 0≤L)
    (h : 2*max (μ+t-r) 0+L ≤ pair r) : 2*(μ+t) ≤ r*(r+1) := by
  unfold pair at h
  linarith [le_max_left (μ+t-r) 0]

theorem twoChanges (μ t L : ℤ) (hL : 0 ≤ L)
    (h : 2*max (μ+t-2) 0 + L ≤ pair 2) : μ+t ≤ 3 := by
  unfold pair at h
  linarith [le_max_left (μ+t-2) 0]

#print axioms distinctRows
#print axioms rowContribution
#print axioms includeFirst
#print axioms degreeBalance
#print axioms centreBalance
#print axioms multiplicity
#print axioms twoChanges
end CAWronskian
