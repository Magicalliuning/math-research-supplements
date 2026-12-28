import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace ForcedSpokes
open Finset
variable {ι : Type*}
/-- The finite-set step after containment of every optimum in a core of equal size. -/
theorem unique_core [DecidableEq ι] (C K : Finset ι)
    (sub : C ⊆ K) (size : C.card = K.card) : C = K :=
  eq_of_subset_of_card_le sub (by omega)

theorem universal_ports [DecidableEq ι] (K U F : Finset ι)
    (sub : F ⊆ K) : (F \ U).card ≤ (K \ U).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hf,hu⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨sub hf,hu⟩

theorem cap (m n a b p : ℕ) (left : a≤4*m) (right : b≤n)
    (total : p=a+b) : p≤4*m+n ∧ (p=4*m+n → a=4*m ∧ b=n) := by omega

theorem point_count (x : ℕ) (cap2 : x≤2) :
    x + (if x=0 then 1 else 0 : ℕ) = 1 + (if x=2 then 1 else 0 : ℕ) := by
  split_ifs <;> omega

theorem incidence (I : Finset ι) (h : ι → ℕ)
    (cap2 : ∀ i ∈ I, h i ≤ 2) :
    (∑ i ∈ I, h i) + (I.filter (fun i => h i=0)).card =
    I.card + (I.filter (fun i => h i=2)).card := by
  have e := sum_congr (s₁ := I) rfl (fun i hi => point_count (h i) (cap2 i hi))
  rw [sum_add_distrib, sum_add_distrib] at e
  simpa [← sum_filter] using e

theorem twice (I : Finset ι) (h : ι → ℕ) :
    2*(I.filter (fun i => h i=2)).card ≤ ∑ i ∈ I, h i := by
  have e : (∑ i ∈ I, if h i=2 then 2 else 0 : ℕ) ≤ ∑ i ∈ I, h i := by
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  simpa [← sum_filter, Nat.mul_comm] using e

theorem interval (I : Finset ι) (h : ι → ℕ) (m : ℕ)
    (cap2 : ∀ i ∈ I, h i ≤ 2) (full : ∑ i ∈ I, h i = 4*m) :
    let z := (I.filter (fun i => h i=0)).card
    I.card-4*m ≤ z ∧ z ≤ I.card-2*m := by
  have a := incidence I h cap2
  have b := twice I h
  dsimp
  omega

theorem split_overlap (m t : ℕ) (cap2 : t≤2*m) :
    ∃ x y : ℕ, x≤m ∧ y≤m ∧ x+y=t := by
  exact ⟨min t m, t-min t m, by omega, by omega, by omega⟩

theorem union_size (n m x y : ℕ) (large : 4*m<n) (hx : x≤m) (hy : y≤m) :
    (2*m-x)+(2*m-y)<n ∧ n-((2*m-x)+(2*m-y)) = n-4*m+(x+y) := by omega

theorem any_matching (n m p e q : ℤ) (heavy : 4*m<n) (hits : e≤4*m)
    (cost : 2*p+n-e≤q) : 2*p<q := by omega

theorem omissions (k t z s : ℤ) (budget : s≤2*k) (pay : 2*k-t+z≤s) :
    z≤t := by omega

theorem endpoints (n m k : ℤ) (v : k=n+4*m) :
    2*k+n-4*m=3*k-8*m ∧ 2*k+n-2*m=3*k-6*m := by omega

#print axioms unique_core
#print axioms universal_ports
#print axioms cap
#print axioms point_count
#print axioms incidence
#print axioms twice
#print axioms interval
#print axioms split_overlap
#print axioms union_size
#print axioms any_matching
#print axioms omissions
#print axioms endpoints
end ForcedSpokes
