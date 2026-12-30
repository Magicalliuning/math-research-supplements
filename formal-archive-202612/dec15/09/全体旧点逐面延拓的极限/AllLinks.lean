import Mathlib.Tactic

namespace Erdos564AllLinks
open Finset

/-- Sorted pivot labels force a collision once there are more successors
    than available symbols. -/
theorem collision {V : Type*} (earlier : V → V → Prop) (Q : ℕ)
    (D : V → V → Fin Q) (red : V → V → V → Prop)
    (law : ∀ x y z, earlier x y → earlier x z → y ≠ z →
      red x y z → D x y ≠ D x z)
    (x : V) (S : Finset V) (afterX : ∀ y ∈ S, earlier x y)
    (size : Q < S.card) :
    ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ ¬ red x y z := by
  by_contra! h
  have inj : Set.InjOn (D x) (S : Set V) := by
    intro y hy z hz eq
    by_contra ne
    exact law x y z (afterX y hy) (afterX z hz) ne (h y hy z hz ne) eq
  have bound := card_le_univ (S.image (D x))
  rw [card_image_of_injOn inj, Fintype.card_fin] at bound
  omega

/-- Count the choices for the outgoing labels when the new vertex has
    exactly u of the s old vertices after it. The first product belongs
    to the old pivots and the second to the new pivot. -/
theorem split_product (Q s u : ℕ) (le : u ≤ s) :
    (∏ j ∈ Ico u s, (Q - j)) * (∏ j ∈ range u, (Q - j)) =
      ∏ j ∈ range s, (Q - j) := by
  rw [mul_comm]
  exact Finset.prod_range_mul_prod_Ico (fun j => Q - j) le

/-- Different labels force at least j*(j-m)/2 independent face bits
    when all label classes have size at most m. -/
theorem mismatch {I : Type*} (S : Finset I) (n : I → ℕ) (j m : ℕ)
    (sum : ∑ i ∈ S, n i = j) (upper : ∀ i ∈ S, n i ≤ m) :
    j * (j - m) ≤ ∑ i ∈ S, n i * (j - n i) := by
  calc
    _ = (∑ i ∈ S, n i) * (j - m) := congrArg (fun x => x * (j - m)) sum.symm
    _ = ∑ i ∈ S, n i * (j - m) := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (upper i hi) _))

#print axioms collision
#print axioms split_product
#print axioms mismatch
end Erdos564AllLinks
