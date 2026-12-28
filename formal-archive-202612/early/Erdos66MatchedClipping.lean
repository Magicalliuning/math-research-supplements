import Mathlib

/-! Packing the collateral damage from trimming occupied sum pairs. -/

namespace Erdos66MatchedClipping
open Finset

variable {V : Type*} [DecidableEq V]

/-- A row partner and the partner in the selected deletion matching are
involutions (fixing unmatched vertices). Their two edges give one witness. -/
def witness (row mate : V → V) (x : V) : Finset V := {x, row x, mate x}

theorem witness_packing (row mate : V → V) (hr : Function.Involutive row)
    (hm : Function.Involutive mate) (D : Finset V) :
    ∃ P ⊆ D, (∀ x ∈ P, ∀ y ∈ P, x ≠ y →
        Disjoint (witness row mate x) (witness row mate y)) ∧ D.card ≤ 9 * P.card := by
  classical
  let W := witness row mate
  let good (P : Finset V) := ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (W x) (W y)
  let candidates := D.powerset.filter good
  have empty : ∅ ∈ candidates := by simp [candidates, good]
  obtain ⟨P,hP,best⟩ := exists_max_image candidates Finset.card ⟨∅,empty⟩
  obtain ⟨sub,apart⟩ := mem_filter.mp hP
  have psub := mem_powerset.mp sub
  refine ⟨P,psub,apart,?_⟩
  let U := P.biUnion W
  have hit (x : V) (hx : x ∈ D) : ∃ v ∈ W x, v ∈ U := by
    by_contra! miss
    have outside : x ∉ P := by
      intro hp
      have self : x ∈ W x := by simp [W,witness]
      exact miss x self (mem_biUnion.mpr ⟨x,hp,self⟩)
    have separated (y : V) (hy : y ∈ P) : Disjoint (W x) (W y) :=
      disjoint_left.mpr fun v hv h => miss v hv (mem_biUnion.mpr ⟨y,hy,h⟩)
    have bigger : insert x P ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx psub),?_⟩
      intro a ha b hb hab
      by_cases hax : a = x
      · subst a
        exact separated b ((mem_insert.mp hb).resolve_left (Ne.symm hab))
      · have haP := (mem_insert.mp ha).resolve_left hax
        by_cases hbx : b = x
        · subst b
          exact (separated a haP).symm
        · exact apart a haP b ((mem_insert.mp hb).resolve_left hbx) hab
    have := best _ bigger
    simp [outside] at this
  have cover : D ⊆ (U ∪ U.image row) ∪ U.image mate := by
    intro x hx
    obtain ⟨v,hv,hu⟩ := hit x hx
    simp only [W,witness,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ hu)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨row x,hu,hr x⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨mate x,hu,hm x⟩)
  have vertices : U.card ≤ P.card * 3 := by
    calc U.card ≤ ∑ x ∈ P, (W x).card := card_biUnion_le
         _ ≤ ∑ _x ∈ P, 3 := sum_le_sum fun x _ => by
           have h := card_insert_le x ({row x, mate x} : Finset V)
           have h' := card_insert_le (row x) ({mate x} : Finset V)
           simp only [card_singleton] at h'
           change ({x, row x, mate x} : Finset V).card ≤ 3
           omega
         _ = _ := by simp
  have c₁ := card_le_card cover
  have c₂ := card_union_le (U ∪ U.image row) (U.image mate)
  have c₃ := card_union_le U (U.image row)
  have c₄ := card_image_le (s := U) (f := row)
  have c₅ := card_image_le (s := U) (f := mate)
  omega

/-- An unmarked lost row pair touching the deletion matching determines
three different occupied vertices as soon as both pairs are off-diagonal. -/
theorem distinct_witness (n x : ℤ) (mate : ℤ → ℤ) (off : 2*x ≠ n)
    (paired : mate x ≠ x) (other : x + mate x ≠ n) :
    (witness (fun u => n-u) mate x).card = 3 := by
  have h₁ : x ≠ n-x := by omega
  have h₂ : n-x ≠ mate x := by omega
  simp [witness,h₁,h₂,Ne.symm paired]

/-- A clipped upper side and a repaired lower side combine into one formula. -/
theorem two_sided_clip (a b s : ℝ) (order : a ≤ b) :
    min s b + max (a-s) 0 = max a (min s b) := by
  rcases le_total s a with h | h
  · rw [min_eq_left (h.trans order),max_eq_left (sub_nonneg.mpr h),max_eq_left h]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),add_zero,max_eq_right (le_min h order)]

end Erdos66MatchedClipping

#print axioms Erdos66MatchedClipping.witness_packing
#print axioms Erdos66MatchedClipping.distinct_witness
#print axioms Erdos66MatchedClipping.two_sided_clip
