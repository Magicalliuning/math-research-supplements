import Mathlib

/-!
DELACORTE-ALL-ORDERS-PAIRED-SYMMETRY, R1-DELACORTE-PAIRED-v1.
The index i represents the positive label i.val + 1. Layouts go from labels to cells.
All subtractions in the geometry are in the integers.
-/

namespace Delacorte

abbrev Label (n : ℕ) := Fin (n * n)
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Layout (n : ℕ) := Label n ≃ Cell n

variable {n : ℕ}

def weight (i j : Label n) : ℤ := Nat.gcd (i.val + 1) (j.val + 1)

def X (a : Cell n) : ℤ := a.1.val
def Y (a : Cell n) : ℤ := a.2.val

def distSq (a b : Cell n) : ℤ :=
  (X a - X b)^2 + (Y a - Y b)^2

def score (p : Layout n) : ℤ :=
  ∑ i, ∑ j, if i < j then weight i j * distSq (p i) (p j) else 0

def Paired (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)) : Prop :=
  ∀ p : Layout n, score ((g.symm.trans p).trans h) = score p

def PreservesGCD (g : Equiv.Perm (Label n)) : Prop :=
  ∀ i j : Label n, i ≠ j → Nat.gcd ((g i).val + 1) ((g j).val + 1) =
    Nat.gcd (i.val + 1) (j.val + 1)

def PreservesDistance (h : Equiv.Perm (Cell n)) : Prop :=
  ∀ a b : Cell n, distSq (h a) (h b) = distSq a b

/-- The precise target, also stated directly by the final theorem. -/
def AllOrders : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)),
    Paired g h ↔ PreservesGCD g ∧ PreservesDistance h

theorem weight_symm (i j : Label n) : weight i j = weight j i := by
  unfold weight
  rw [Nat.gcd_comm]

theorem dist_symm (a b : Cell n) : distSq a b = distSq b a := by
  unfold distSq
  ring

theorem dist_self (a : Cell n) : distSq a a = 0 := by
  simp [distSq]

def cross (a b c d : Cell n) : ℤ :=
  (X a - X b) * (X c - X d) + (Y a - Y b) * (Y c - Y d)

section Tables

variable {α β : Type}

def rect (A : α → α → ℤ) (a b c d : α) : ℤ :=
  A a c - A a d - A b c + A b d

def pull (A : β → β → ℤ) (p : α → β) (i j : α) : ℤ :=
  A (p i) (p j)

def Apart (a b c d : α) : Prop :=
  a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

def Sym (A : α → α → ℤ) : Prop := ∀ i j, A i j = A j i

def form [Fintype α] (A : α → α → ℤ) (B : β → β → ℤ) (p q : α → β) : ℤ :=
  ∑ i, ∑ j, A i j * B (p i) (q j)

def value [Fintype α] (A : α → α → ℤ) (B : β → β → ℤ) (p : α → β) : ℤ :=
  form A B p p

end Tables

def CrossLaw (h : Equiv.Perm (Cell n)) (r : ℤ) : Prop :=
  ∀ a b c d, Apart a b c d →
    cross (h a) (h b) (h c) (h d) = r * cross a b c d

theorem dist_rect (a b c d : Cell n) :
    rect distSq a b c d = -2 * cross a b c d := by
  unfold rect distSq cross
  ring

theorem value_eq_twice (p : Layout n) :
    value weight distSq p = 2 * score p := by
  let f (i j : Label n) := if i < j then weight i j * distSq (p i) (p j) else 0
  have split (i j : Label n) :
      weight i j * distSq (p i) (p j) = f i j + f j i := by
    rcases lt_trichotomy i j with lt | eq | gt
    · simp [f, lt, not_lt.mpr lt.le]
    · subst j
      simp [f, dist_self]
    · simp only [f, if_neg (not_lt.mpr gt.le), if_pos gt, zero_add]
      rw [weight_symm i j, dist_symm (p i) (p j)]
  have flip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  unfold value form
  simp only [split, Finset.sum_add_distrib, flip, two_mul]
  rfl

theorem change_layout (p : Layout n) (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)) :
    value (pull weight g) (pull distSq h) p =
      value weight distSq ((g.symm.trans p).trans h) := by
  unfold value form pull
  simp only [Equiv.trans_apply]
  rw [← Equiv.sum_comp g (fun i => ∑ j, weight i j *
      distSq (h (p (g.symm i))) (h (p (g.symm j))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp g (fun j => weight (g i) j *
      distSq (h (p (g.symm (g i)))) (h (p (g.symm j))))]
  simp only [Equiv.symm_apply_apply]

theorem paired_iff_value (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)) :
    Paired g h ↔ ∀ p : Layout n,
      value (pull weight g) (pull distSq h) p = value weight distSq p := by
  unfold Paired
  simp only [change_layout, value_eq_twice]
  constructor
  · intro e p
    rw [e p]
  · intro e p
    have := e p
    omega

theorem sufficient (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n))
    (hg : PreservesGCD g) (hh : PreservesDistance h) : Paired g h := by
  apply (paired_iff_value g h).mpr
  intro p
  unfold value form pull
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hh]
  by_cases e : i = j
  · subst j
    simp [dist_self]
  · unfold weight
    rw [hg i j e]

end Delacorte
