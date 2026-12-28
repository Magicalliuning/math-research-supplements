import Mathlib
namespace PartialCells

def v : Fin 4 → Fin 4 → ℤ := ![![0,2,1,1],![1,0,-1,1],![-2,-1,0,2],![2,-2,3,1]]

def pair (i j : Fin 4) : ℤ := ∑ k : Fin 4, v i k * v j k

theorem coordinates :
    (∀ i j, pair i j = if i = j then (![6,3,9,18] : Fin 4 → ℤ) i else 0) ∧
    (∀ i : Fin 4, i ≠ 3 → v i i = 0) ∧
    (∀ p : Fin 4, v 3 p ≠ 0 ∧ ∃ i : Fin 4, i ≠ 3 ∧ i ≠ p ∧ v i p ≠ 0) := by
  decide

#print axioms coordinates
end PartialCells
