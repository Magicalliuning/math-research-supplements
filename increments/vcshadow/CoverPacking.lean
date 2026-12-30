import CoverChain

/-!
# Simultaneous bounds for any set of distinct two-point covers

Each step reduces both the VC parameter and the smaller member size
by one and doubles the number of required larger members on lifting.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F C : Finset (Finset α)}
    {d m : ℕ}

theorem Covers.failure (h : Covers m F C) (hd : 2 ≤ d) (hm : d < m)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    C.card + 3 ≤ d ∧ 2^C.card * (2 * (m - C.card) + 3) ≤ (upper m F).card := by
  induction d, hd using Nat.le_induction generalizing F C m with
  | base =>
    have hl : Large 2 F := fun A ha => by have := hr A ha;omega
    have hh := dimension_two_shadow hne hac hv hl
    exact (hn (hh.2.mp (le_antisymm hh.1 hbad))).elim
  | succ k hk ih =>
    rcases C.eq_empty_or_nonempty with rfl | ⟨P,hp⟩
    · rw [card_empty,pow_zero,one_mul,Nat.sub_zero]
      refine ⟨by omega,?_⟩
      by_contra! hlt
      have hh := adjacent_few_upper (by omega : 1 ≤ k+1) hm hne hac hv hr (by omega)
      exact hn (hh.2.mp (le_antisymm hh.1 hbad))
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (h P hp).1
    have hh := h.pair hr hp
    obtain ⟨hD,hb,hn'⟩ := hh.descent (by omega) hm hne hac hv hbad hn
    have hm1 : k < m-1 := by omega
    have hr' (T : Finset α) (ht : T ∈ twins x y F) :
        T.card = m-1 ∨ T.card = m-1+1 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      exact hh.lower_ranks hac ht
    obtain ⟨hlen,hlift⟩ := ih (h.lower hac hxy) hm1 hD (twins_ac hac x y)
      (double_vc (project_vc hv x) y) hr' hb hn'
    have hc := card_erase_add_one hp
    refine ⟨by omega,?_⟩
    have he : m-C.card = m-1-(C.erase {x,y}).card := by omega
    rw [he,← hc,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 2 hlift).trans (count_upper_twins hac x y)

theorem cover_packing_shadow (h : Covers m F C) (hd : 2 ≤ d) (hm : d < m)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hbound : d ≤ C.card+2 ∨ (upper m F).card < 2^C.card * (2 * (m-C.card) + 3)) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hlt : F.card < (shadow d F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  by_cases hn : Layer d F
  · exact ⟨(layer_eq_card hn).le,fun _ => hn,layer_eq_card⟩
  have := h.failure hd hm hne hac hv hr (le_of_not_gt hlt) hn
  omega

theorem single_cover_bound {x y : α} (hxy : x ≠ y) (h : PairCover m F x y)
    (hd : 2 ≤ d) (hm : d < m) (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hc : (upper m F).card ≤ 4*m+1) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hh : Covers m F {{x,y}} := by
    intro P hp
    obtain rfl := mem_singleton.mp hp
    refine ⟨card_pair hxy,?_⟩
    intro A ha
    obtain ⟨hA,hc'⟩ := upper_iff.mp ha
    rcases (h _ hA).resolve_left (Ne.symm hc'.ne) with ⟨_,hx | hy⟩
    · exact ⟨x,mem_insert_self _ _,hx⟩
    exact ⟨y,mem_insert_of_mem (mem_singleton_self _),hy⟩
  refine cover_packing_shadow hh hd hm hne hac hv
    (fun A ha => (h _ ha).imp_right And.left) (Or.inr ?_)
  rw [card_singleton,pow_one]
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Covers.failure
#print axioms VCShadow.FieldProof.cover_packing_shadow
#print axioms VCShadow.FieldProof.single_cover_bound
