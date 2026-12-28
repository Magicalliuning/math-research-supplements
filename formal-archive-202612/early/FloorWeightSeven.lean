import Std

/-!
# A finite certificate for floor sums of total coefficient seven

At the rational number attached to each row, its floor sum is strictly
smaller than every subsequent row's.  The last row has no competitors.
All compositions of seven occur in the table up to permutation.
-/

namespace FloorWeightSeven

structure Row where
  terms : List Nat
  numerator : Nat
  denominator : Nat
  deriving DecidableEq, Repr

def rows : List Row := [
  ⟨[1,1,1,1,1,1,1], 1, 2⟩, ⟨[1,1,1,1,1,2], 2, 3⟩,
  ⟨[1,1,1,1,3], 1, 2⟩, ⟨[1,1,1,2,2], 3, 4⟩,
  ⟨[1,2,2,2], 1, 3⟩, ⟨[1,1,1,4], 2, 3⟩,
  ⟨[1,1,2,3], 4, 5⟩, ⟨[1,1,5], 3, 4⟩,
  ⟨[1,3,3], 1, 2⟩, ⟨[1,2,4], 2, 3⟩,
  ⟨[2,2,3], 1, 4⟩, ⟨[2,5], 1, 3⟩,
  ⟨[1,6], 3, 4⟩, ⟨[3,4], 1, 5⟩, ⟨[7], 1, 2⟩ ]

def value (ns : List Nat) (p q : Nat) : Nat :=
  (ns.map fun n => n*p/q).sum

def strictlyPeels : List Row → Bool
  | [] => true
  | r :: rest =>
    0 < r.numerator && r.numerator < r.denominator &&
    rest.all (fun s =>
      value r.terms r.numerator r.denominator < value s.terms r.numerator r.denominator) &&
    strictlyPeels rest

/-- Prepending one or increasing the first part generates every composition
of the next integer. -/
def next (ns : List Nat) : List (List Nat) :=
  match ns with
  | [] => [[1]]
  | k :: ks => [1 :: k :: ks, (k+1) :: ks]

def compositions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (compositions n).flatMap next

theorem composition_mem (ns : List Nat) (hp : ∀ k ∈ ns, 0 < k) :
    ns ∈ compositions ns.sum := by
  suffices gen : ∀ (n : Nat) (xs : List Nat), xs.sum = n → (∀ k ∈ xs, 0 < k) →
      xs ∈ compositions n by exact gen _ ns rfl hp
  intro n
  induction n with
  | zero =>
    intro xs he pos
    cases xs with
    | nil => decide
    | cons k ks =>
      have := pos k (by simp)
      simp only [List.sum_cons] at he
      omega
  | succ n ih =>
    intro xs he pos
    cases xs with
    | nil => simp at he
    | cons k ks =>
      have pk := pos k (by simp)
      have tailPos (j : Nat) (h : j ∈ ks) : 0 < j := pos j (by simp [h])
      simp only [List.sum_cons] at he
      apply List.mem_flatMap.mpr
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          refine ⟨ks, ih ks (by omega) tailPos, ?_⟩
          cases ks <;> simp [next]
        | succ k =>
          refine ⟨(k+1) :: ks, ih _ (by simp; omega) ?_, by simp [next]⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl | h
          · omega
          · exact tailPos j h

theorem all_compositions_covered :
    ∀ ns ∈ compositions 7, ∃ r ∈ rows, ns.Perm r.terms := by decide +kernel

theorem every_weight_seven_list (ns : List Nat) (hs : ns.sum = 7) (hp : ∀ k ∈ ns, 0 < k) :
    ∃ r ∈ rows, ns.Perm r.terms := by
  apply all_compositions_covered
  simpa only [← hs] using composition_mem ns hp

theorem certificate_correct : strictlyPeels rows = true := by decide +kernel

#print axioms every_weight_seven_list
#print axioms certificate_correct

end FloorWeightSeven
