import Mathlib.Tactic

/-! Slots are numbered from 0. A true flag denotes a central vertex.
Pairwise realizability provides three kinds of inequalities. No global
choice of the triple witnessing an individual inequality is required. -/

namespace PrefixRigidity
open Finset

def prior (flag : ℕ → Bool) (n : ℕ) := ((range n).filter (fun i => flag i)).card

theorem next (flag : ℕ → Bool) (n : ℕ) :
    prior flag (n+1) = prior flag n + if flag n then 1 else 0 := by
  unfold prior
  rw [range_add_one,filter_insert]
  have hn : n ∉ (range n).filter (fun i => flag i) := by simp
  split <;> simp [hn]

theorem rigid (flag : ℕ → Bool) (value : ℕ → ℕ) (n goal : ℕ) (fits : goal ≤ n)
    (left : ∀ i < n, flag i = false → value i ≤ i)
    (right : ∀ i < n, flag i = false → goal+i+1 ≤ value i+n)
    (pair : ∀ i j, i < j → j < n → flag i = false → flag j = false →
      value j+i+1 ≤ value i+j) :
    goal ≤ prior flag n ∧ (prior flag n = goal →
      ∀ i < n, flag i = false → value i = prior flag i) := by
  induction n generalizing goal with
  | zero =>
    simp [prior,show goal = 0 by omega]
  | succ n ih =>
    have l : ∀ i < n, flag i = false → value i ≤ i :=
      fun i h => left i (by omega)
    have p : ∀ i j, i < j → j < n → flag i = false → flag j = false →
      value j+i+1 ≤ value i+j := fun i j h hj => pair i j h (by omega)
    rw [next]
    cases ht : flag n with
    | true =>
      have r : ∀ i < n, flag i = false → (goal-1)+i+1 ≤ value i+n := by
        intro i hi h
        have := right i (by omega) h
        omega
      obtain ⟨bound,exactly⟩ := ih (goal-1) (by omega) l r p
      simp only [if_true]
      refine ⟨by omega,?_⟩
      intro eq i hi f
      have ne : i ≠ n := by intro e; subst i; simp [ht] at f
      exact exactly (by omega) i (by omega) f
    | false =>
      have r : ∀ i < n, flag i = false → value n+i+1 ≤ value i+n :=
        fun i hi f => pair i n hi (by omega) f ht
      obtain ⟨bound,exactly⟩ := ih (value n) (left n (by omega) ht) l r p
      have before := right n (by omega) ht
      simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      refine ⟨by omega,?_⟩
      intro eq i hi f
      by_cases e : i = n
      · subst i
        omega
      exact exactly (by omega) i (by omega) f

/-- A single allowed triple of centre slots suffices for uniqueness. -/
theorem unique (flag : ℕ → Bool) (value : ℕ → ℕ) (n : ℕ) (large : 3 ≤ n)
    (atMost : prior flag n ≤ 3)
    (left : ∀ i < n, flag i = false → value i ≤ i)
    (right : ∀ i < n, flag i = false → 3+i+1 ≤ value i+n)
    (pair : ∀ i j, i < j → j < n → flag i = false → flag j = false →
      value j+i+1 ≤ value i+j) :
    prior flag n = 3 ∧ ∀ i < n, flag i = false → value i = prior flag i := by
  obtain ⟨ge,eq⟩ := rigid flag value n 3 large left right pair
  exact ⟨by omega,eq (by omega)⟩

/-- Once three distinct positions are singleton classes, a transversal
missing only their central face conflicts with every transversal required
to contain that face. -/
theorem singleton_bound {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (slot : V → I) (full : Function.Surjective slot)
    (singletons : Finset I)
    (s : singletons.card ≤ 2)
    (multiple : ∀ i, i ∉ singletons → 2 ≤ Fintype.card {v // slot v = i}) :
    2 * Fintype.card I ≤ Fintype.card V + 2 := by
  classical
  have one (i : I) : 1 ≤ Fintype.card {v // slot v = i} := by
    obtain ⟨v,hv⟩ := full i
    exact Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
  have h : ∑ _i : I, 2 ≤ ∑ i : I, (Fintype.card {v // slot v = i} +
        if i ∈ singletons then 1 else 0) := by
    apply sum_le_sum
    intro i _
    split
    · have := one i
      omega
    · exact multiple i (by assumption)
  rw [sum_add_distrib,← sum_filter] at h
  have eq : ∑ i : I, Fintype.card {v // slot v = i} = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv slot)
  rw [eq] at h
  simp at h
  omega

#print axioms rigid
#print axioms unique
#print axioms singleton_bound
end PrefixRigidity
