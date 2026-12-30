import Std
set_option autoImplicit false
namespace Loss

variable {ι : Type}

/-- The carrier can be the indices remaining after any chosen deletions.
    This lemma only uses the reflexive transitive relation on that carrier. -/
theorem no_route (reach : ι → ι → Prop)
    (refl : ∀ i, reach i i)
    (trans : ∀ i j k, reach i j → reach j k → reach i k)
    (left right : ι → Prop) :
    (∀ i j, left i → right j → ¬reach i j) ↔
    (∃ takeQ : ι → Prop, (∀ i, left i → takeQ i) ∧
      (∀ j, right j → ¬takeQ j) ∧ (∀ i j, takeQ i → reach i j → takeQ j)) := by
  constructor
  · intro hit
    refine ⟨fun j => ∃ i, left i ∧ reach i j, ?_, ?_, ?_⟩
    · exact fun i hi => ⟨i, hi, refl i⟩
    · rintro j hj ⟨i,hi,hij⟩
      exact hit i j hi hj hij
    · rintro i j ⟨a,ha,h⟩ r
      exact ⟨a,ha,trans a i j h r⟩
  · rintro ⟨takeQ,h₁,h₂,h₃⟩ i j hi hj h
    exact h₂ j hj (h₃ i j (h₁ i hi) h)

theorem strict_loss (k c n m b L F q r : Nat)
    (total : k = n+c) (subset : m ≤ c) (loss : L ≤ n)
    (retain : b ≤ q) (qsub : q ≤ m) (ports : r ≤ m+2*q)
    (pack : r + (n-L) + (c-m) ≤ k)
    (minCommon : r + (n-L) + (c-m) = k → c ≤ c-q+F) :
    r ≤ m+L ∧ (b > F ∨ L > 2*F → r < m+L) := by omega

theorem no_overrun (m L F D r : Nat)
    (loss : L ≤ D) (separate : L = D → F = 0)
    (basic : r ≤ m+L) (strict : L > 2*F → r < m+L)
    (small : L = 0 ∨ D ≤ 1) : r ≤ m := by omega

/-- A check on the seam penalty for a path with four matched pairs. -/
def A : List Nat := [2,4]
def B : List Nat := [1,3]
def w (j : Nat) : Nat :=
  (B.filter (· ≤ j)).length + (A.filter (· > j)).length +
  (if 0 < j ∧ j < 4 ∧ j ∉ B ∧ j+1 ∉ A then 1 else 0)
def ordered : List (Nat × Nat) :=
  A.flatMap (fun i => (B.filter (fun j => i ≤ j)).map (fun j => (i,j)))

theorem gap : (List.range 5).map w = [2,3,3,3,2] ∧ ordered = [(2,3)] := by decide

#print axioms no_route
#print axioms strict_loss
#print axioms no_overrun
#print axioms gap
end Loss
