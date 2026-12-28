import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.LinearCombination

namespace PrivateTrees
open Finset
variable {I V : Type*} [Finite I] [DecidableEq V]

/-- Even after paying for two right vertices by one common element,
match every all-private left vertex to a distinct remaining neighbour.
The expansion hypothesis is the one obtained by counting edges in a forest. -/
theorem reserve_after_pair (N : I → Finset V) (D : Finset V) (small : D.card ≤ 2)
    (tree : ∀ s : Finset I, s.Nonempty → 2*s.card+1 ≤ (s.biUnion N).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ N i \ D := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i => N i \ D)).mp
  intro s
  by_cases hs : s.Nonempty
  · have h := tree s hs
    have pos := card_pos.mpr hs
    let A := s.biUnion (fun i => N i \ D)
    have sub : s.biUnion N ⊆ A ∪ D := by
      intro v hv
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
      by_cases hd : v ∈ D
      · exact mem_union.mpr (Or.inr hd)
      · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hv,hd⟩⟩))
    have le := (card_le_card sub).trans (card_union_le A D)
    change s.card ≤ A.card
    omega
  · have h : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    simp [h]

theorem reserve_regular (N : I → Finset V) (r : ℕ) (hr : 3≤r)
    (inc : ∀ s : Finset I, r*s.card ≤ r*(s.biUnion N).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ N i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro s
  exact Nat.le_of_mul_le_mul_left (inc s) (by omega)

theorem tree_expansion (r n v : ℕ) (hr : 3≤r)
    (edges : r*n+1 ≤ n+v) : 2*n+1≤v := by
  have h := Nat.mul_le_mul_right n hr
  omega

theorem prune (r n : ℕ) (hr : 3≤r) (hn : n<r) : max 1 n ≤ r-1 := by omega

/-- K is the total residual budget and i is the incidence count. -/
theorem excess_one (p u i k : ℤ) (connected : p+u-1≤i)
    (caps : i≤p+k) (excess : k<u) : u=k+1 ∧ i=p+k := by omega

theorem left_count (p u k leaves surplus : ℤ)
    (account : k=p-leaves+surplus) (extra : u=k+1)
    (optimal : u≤p) : surplus+1≤leaves ∧ (u<p → surplus+2≤leaves) := by omega

theorem tie_saturated (p u i d : ℤ) (tie : u=p)
    (tree : i=p+u-1) (slot : i≤d) (optimal : d≤i) :
    d=2*u-1 ∧ d=i := by omega

theorem right_count (u d leaves surplus : ℤ) (tree : d=2*u-1)
    (account : d=2*u-leaves+surplus) : leaves=surplus+1 := by omega

theorem two_leaves (p u a b : ℕ) (opt : u≤p)
    (l : 1≤a) (strict : u<p → 2≤a) (tie : u=p → 1≤b) :
    2≤a+b := by omega

theorem separated (a b : ℕ) (excess : b+1≤a) (charged : a≤b) : False := by omega

theorem component_cost (r p k bought cost bad : ℤ)
    (budget : bought+k=(r-1)*p) (charge : cost≤k+bad) :
    bought+cost≤(r-1)*p+bad := by omega

theorem defect (r p t q v b k : ℤ) (hr : 3≤r)
    (cover : t≤v+(r-1)*k+b) (packing : q+k≤p) :
    t-(r-1)*p≤v-(r-1)*q+b := by
  have h := mul_le_mul_of_nonneg_left packing (show (0:ℤ)≤r-1 by omega)
  rw [mul_add] at h
  omega

#print axioms reserve_after_pair
#print axioms reserve_regular
#print axioms tree_expansion
#print axioms prune
#print axioms excess_one
#print axioms left_count
#print axioms tie_saturated
#print axioms right_count
#print axioms two_leaves
#print axioms separated
#print axioms component_cost
#print axioms defect
end PrivateTrees
