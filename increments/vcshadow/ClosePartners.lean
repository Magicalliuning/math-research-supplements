import ModePair

/-!
# The same two close smaller rows for exponentially many larger rows

At separation d-1 the intersection with either smaller row cannot be
enlarged at any earlier pattern. This freezes both intersections.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {Q I A B X Y : Finset α}
    {d k : ℕ}

def partners (k : ℕ) (F : Finset (Finset α)) (A B : Finset α) :=
  (upper B.card F).filter fun C => (A \ C).card = k ∧ (B \ C).card = k ∧
    ((A ∩ C) \ (B ∩ C)).card = 1

theorem freeze (hr : CrossDistance k F) (ha : A ∈ F) (hX : X ⊆ A)
    (hc : A.card = X.card + k) {C : Finset α} (hC : C ∈ F)
    (hlt : A.card < C.card) (hs : X ⊆ C) :
    A ∩ C = X ∧ (A \ C).card = k := by
  have hl := hr A ha C hC hlt
  have hh := card_sdiff_add_card_inter A C
  have he := subset_inter hX hs
  have := card_le_card he
  exact ⟨(eq_of_subset_of_card_le he (by omega)).symm,by omega⟩

theorem Pattern.partners (h : Pattern d F Q I) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hd : k+1 = d) (hr : CrossDistance k F) :
    ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A.card ≤ B.card ∧
      (A \ B).card ≤ d ∧ 2^k ≤ (FieldProof.partners k F A B).card := by
  have hi : I.card = k := by
    have := h.min_distance hr
    have := h.small
    omega
  obtain ⟨A,ha,B,hb,x,hx,hxa,hxb,hA,hB,hab,hs,hmode⟩ :=
    h.nested_pair hv (by omega) hl
  have hne : A ≠ B := fun he => hxb (he ▸ hxa)
  have hxy : (Q ∩ A) \ (Q ∩ B) = {x} := by
    have hnb : x ∉ Q ∩ B := fun hh => hxb (mem_inter.mp hh).2
    exact Subset.antisymm (fun _ hh => mem_singleton.mpr
      ((mem_insert.mp (hs (mem_sdiff.mp hh).1)).resolve_right (mem_sdiff.mp hh).2))
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,hxa⟩,hnb⟩))
  have hlow : (A \ B).card ≤ d := by
    have hsub : A \ B ⊆ insert x (A \ Q) := by
      intro i hia
      obtain ⟨hiA,hin⟩ := mem_sdiff.mp hia
      by_cases hiQ : i ∈ Q
      · have hh := hxy.subset (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hiQ,hiA⟩,
          fun hm => hin (mem_inter.mp hm).2⟩)
        exact mem_insert.mpr (Or.inl (mem_singleton.mp hh))
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hiA,hiQ⟩)
    have hc := card_sdiff_add_card_inter A Q
    rw [inter_comm] at hc
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega
  have hsub : Populated B.card F (insert x (Q ∩ B)) ⊆ FieldProof.partners k F A B := by
    intro C hc
    obtain ⟨hu,ht⟩ := mem_filter.mp hc
    obtain ⟨hC,hlC⟩ := upper_iff.mp hu
    have ha' := freeze hr ha (inter_subset_right (s₁ := Q)) (by omega)
      hC (hab.trans_lt hlC) (hs.trans ht)
    have hb' := freeze hr hb (inter_subset_right (s₁ := Q)) (by omega)
      hC hlC ((subset_insert _ _).trans ht)
    exact mem_filter.mpr ⟨hu,ha'.2,hb'.2,by rw [ha'.1,hb'.1,hxy,card_singleton]⟩
  exact ⟨A,ha,B,hb,hne,hab,hlow,(by have hh := hmode.count;rw [hi] at hh;exact hh.trans (card_le_card hsub))⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Pattern.partners
