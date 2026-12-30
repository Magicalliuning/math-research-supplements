import Mathlib

namespace Erdos66ParabolaDirections

open Finset

/-- After normalizing the first three points, the fourth imposes a binary quadratic. -/
theorem fourth_equation {F : Type*} [Field F] (a b u v : F) :
    (a*u+b*v)^2 - a^2*u - b^2*v =
      u*(u-1)*a^2 + 2*u*v*a*b + v*(v-1)*b^2 := by ring

/-- The affine chart uses directions (1,t). The omitted direction is (0,1). -/
def directionValue {F : Type*} [Field F] (A B C : F) : Option F → F
  | none => A
  | some t => A*t^2+B*t+C

private theorem slope_zero {F : Type*} [Field F] {A B C x y : F}
    (hx : A*x^2+B*x+C = 0) (hy : A*y^2+B*y+C = 0) (hxy : x ≠ y) :
    A*(x+y)+B = 0 := by
  have h : (x-y)*(A*(x+y)+B) = 0 := by linear_combination hx - hy
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)

theorem at_most_two_directions {F : Type*} [Field F] [DecidableEq F]
    (S : Finset (Option F)) (A B C : F) (hB : B ≠ 0)
    (h : ∀ s ∈ S, directionValue A B C s = 0) : S.card ≤ 2 := by
  by_contra! hlarge
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp hlarge
  have hi' := h i hi
  have hj' := h j hj
  have hk' := h k hk
  cases i <;> cases j <;> cases k <;> simp_all only [directionValue,
    ne_eq, Option.some.injEq, not_true_eq_false, zero_mul, zero_add]
  all_goals
    first
    | rename_i x y z
      have h₁ := slope_zero hi' hj' hij
      have h₂ := slope_zero hi' hk' hik
      have hprod : A * (y-z) = 0 := by linear_combination h₁-h₂
      have hA := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hjk)
      simp_all
    | rename_i x y
      have hprod : B*(x-y) = 0 := by linear_combination hj'-hk'
      simp_all [mul_eq_zero, sub_eq_zero]
    | rename_i x y
      have hprod : B*(x-y) = 0 := by linear_combination hi'-hk'
      simp_all [mul_eq_zero, sub_eq_zero]
    | rename_i x y
      have hprod : B*(x-y) = 0 := by linear_combination hi'-hj'
      simp_all [mul_eq_zero, sub_eq_zero]

/-- Used with the intersections of the worst translate from each parabola class. -/
theorem four_subset_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (classes : Finset ι) (hits : ι → Finset α)
    (hsub : ∀ i ∈ classes, hits i ⊆ P)
    (hmult : ∀ T ∈ P.powersetCard 4, (classes.filter (fun i ↦ T ⊆ hits i)).card ≤ 2) :
    ∑ i ∈ classes, (hits i).card.choose 4 ≤ 2 * P.card.choose 4 := by
  classical
  have row (i : ι) (hi : i ∈ classes) :
      (hits i).powersetCard 4 = (P.powersetCard 4).filter (fun T ↦ T ⊆ hits i) := by
    ext T
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun hs ↦ ⟨⟨hs.1.trans (hsub i hi), hs.2⟩, hs.1⟩,
           fun hs ↦ ⟨hs.2, hs.1.2⟩⟩
  calc
    _ = ∑ i ∈ classes, ∑ T ∈ P.powersetCard 4, if T ⊆ hits i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← card_powersetCard 4 (hits i), row i hi]
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ T ∈ P.powersetCard 4, (classes.filter (fun i ↦ T ⊆ hits i)).card := by
      rw [sum_comm]
      simp only [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _T ∈ P.powersetCard 4, 2 := sum_le_sum hmult
    _ = _ := by simp [card_powersetCard, Nat.mul_comm]

end Erdos66ParabolaDirections

#print axioms Erdos66ParabolaDirections.fourth_equation
#print axioms Erdos66ParabolaDirections.at_most_two_directions
#print axioms Erdos66ParabolaDirections.four_subset_bound
