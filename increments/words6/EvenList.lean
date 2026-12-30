import Even
import Ordinary

/-! Statement for the ordinary representation number as the infimum over
positive multiplicities of list words. -/

namespace Words6.EvenSide
open ListWord

def U (n : ℕ) := graph (incidence n)

theorem U_adj (n : ℕ) (i : Fin n) (S : Finset (Fin n)) :
    (U n).Adj (.inl i) (.inr S) ↔ i ∈ S := Iff.rfl

theorem U_parts (n : ℕ) : Parts (U n) :=
  ⟨fun _ _ h => h,fun _ _ h => h⟩

theorem main (k : ℕ) (hk : 3 ≤ k) :
    representationNumber (U (2*k)) = (k : ℕ∞) + 1 := by
  simpa only [U,Nat.cast_add,Nat.cast_one] using of_relation (universal k hk)

theorem fewer_vertices (k : ℕ) (hk : 3 ≤ k) :
    representationNumber (graph (truncated k)) = (k : ℕ∞) + 1 := by
  simpa only [Nat.cast_add,Nat.cast_one] using of_relation (still_sharp k hk)

#print axioms main
#print axioms fewer_vertices
end Words6.EvenSide
