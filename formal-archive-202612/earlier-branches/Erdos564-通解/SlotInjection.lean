import Mathlib.Tactic

/-! Independent proof of the prefix condition by a rank injection.
Each counter vertex at position i with value c is mapped to i-c.
The pair constraints imply these images are strictly increasing.
This proof does not import PrefixRigidity. -/

namespace SlotInjection
open Finset

theorem positions (A : Finset ℕ) (n t : ℕ) (v : ℕ → ℕ)
    (left : ∀ i ∈ A, v i ≤ i)
    (right : ∀ i ∈ A, t + i + 1 ≤ v i + n)
    (pair : ∀ i ∈ A, ∀ j ∈ A, i < j → v j + i + 1 ≤ v i + j) :
    A.card ≤ n - t ∧
    (A.card = n-t → ∀ i ∈ A, (A.filter (fun j => j < i)).card = i - v i) := by
  let f := fun i => i - v i
  have order (i) (hi : i ∈ A) (j) (hj : j ∈ A) : f i < f j ↔ i < j := by
    unfold f
    have il := left i hi
    have jl := left j hj
    rcases lt_trichotomy i j with h | h | h
    · have := pair i hi j hj h
      omega
    · subst j
      simp
    · have := pair j hj i hi h
      omega
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro i hi j hj eq
    have one := order i hi j hj
    have two := order j hj i hi
    omega
  have sub : A.image f ⊆ range (n-t) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have l := left i hi
    have r := right i hi
    apply mem_range.mpr
    unfold f
    omega
  have count := card_image_of_injOn inj
  have bound := card_le_card sub
  rw [count,card_range] at bound
  refine ⟨bound,?_⟩
  intro eq i hi
  have all : A.image f = range (n-t) := eq_of_subset_of_card_le sub
    (by rw [count,card_range,eq])
  have init : (A.filter (fun j => j < i)).image f = range (f i) := by
    ext y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨mem,lt⟩ := mem_filter.mp hj
      exact mem_range.mpr ((order j mem i hi).mpr lt)
    · intro h
      have small := mem_range.mp h
      have hr := mem_range.mp (sub (mem_image_of_mem f hi))
      have inside : y ∈ A.image f := all.symm ▸ mem_range.mpr (lt_trans small hr)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp inside
      exact mem_image_of_mem f (mem_filter.mpr ⟨hj,(order j hj i hi).mp small⟩)
  have h := congrArg Finset.card init
  rw [card_range,card_image_of_injOn (fun _ ha _ hb => inj (mem_filter.mp ha).1
    (mem_filter.mp hb).1)] at h
  exact h

/-- Every triple of central slots except one is blue. A set all of
whose central triples are red has at most three central slots. -/
theorem centres {I : Type*} (S E : Finset I) (three : E.card = 3)
    (allowed : ∀ T ⊆ S, T.card = 3 → T = E) :
    S.card ≤ 3 ∧ (3 ≤ S.card → S = E) := by
  classical
  by_cases enough : 3 ≤ S.card
  · obtain ⟨T,sub,hT⟩ := exists_subset_card_eq enough
    have h := allowed T sub hT
    subst T
    have back : S ⊆ E := by
      intro x hx
      by_contra ne
      have len : 2 ≤ E.card := by omega
      obtain ⟨Y,ey,sy⟩ := exists_subset_card_eq len
      have xy : x ∉ Y := fun h => ne (ey h)
      have eq := allowed (insert x Y) (insert_subset hx (ey.trans sub))
        (by rw [card_insert_of_notMem xy,sy])
      exact ne (eq ▸ mem_insert_self x Y)
    have eq := Subset.antisymm back sub
    exact ⟨by rw [eq,three],fun _ => eq⟩
  · exact ⟨by omega,fun h => (enough h).elim⟩

#print axioms positions
#print axioms centres
end SlotInjection
