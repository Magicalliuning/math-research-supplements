import ModeCounts

/-!
# Local tests based on unequal sizes, large overlaps and actual extensions

All the criteria allow arbitrary ambient points and all ranks. For
two adjacent ranks the distinguished face is the entire upper member.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {d m : ℕ} {z : α}

theorem failure_face (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hbad : (shadow d F).card ≤ F.card)
    (hn : ¬ Layer d F) (z : α) :
    ∃ A B D I x, z ∉ D ∧ ActiveFace d F A B D I x := by
  obtain ⟨Q,I,hp,hz⟩ := failure_pattern hd hne hac hv hl hbad hn z
  obtain ⟨x,hx⟩ := hp.live
  obtain ⟨A,B,D,hD,hh⟩ := hp.active hac hx
  exact ⟨A,B,D,I,x,fun he => hz (hD he),hh⟩

theorem extension_test (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (h : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d →
      ∀ S ⊆ B, S.card = (A ∩ B).card + 1 →
        (Populated A.card F S).card < 2^(A \ B).card) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine NoPattern.classify ?_ hd hne hac hv hl
  intro Q I hp
  obtain ⟨x,hx⟩ := hp.live
  obtain ⟨A,ha,B,hb,he,hc,S,hs,hsc,hcnt⟩ := hp.local_count hx
  exact (h A ha B hb he hc S hs hsc).not_ge hcnt

theorem overlap_test (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (h : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d →
      (largeNeighbors F A.card B).card ≤ (A \ B).card) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine NoPattern.classify ?_ hd hne hac hv hl
  intro Q I hp
  obtain ⟨x,hx⟩ := hp.live
  obtain ⟨A,B,D,_,he⟩ := hp.active hac hx
  have hle := card_le_card he.inside
  have hs := he.size
  exact (he.directions.trans_le he.neighbors).not_ge
    ((h A he.low B he.high (by omega) (he.close.trans_lt he.small)).trans he.close)

theorem local_moves_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (h : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d →
      ∀ D ⊆ B, D.card = A.card+1 → z ∉ D →
        (movesIn F A.card D).card ≤ (A \ B).card) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hlt : F.card < (shadow d F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  by_cases hn : Layer d F
  · exact ⟨(layer_eq_card hn).le,fun _ => hn,layer_eq_card⟩
  obtain ⟨A,B,D,_,_,hz,he⟩ := failure_face hd hne hac hv hl (le_of_not_gt hlt) hn z
  have hle := card_le_card he.inside
  have hs := he.size
  exact (he.directions.not_ge ((h A he.low B he.high (by omega)
    (he.close.trans_lt he.small) D he.inside hs hz).trans he.close)).elim

theorem adjacent_moves_shadow (hd : 1 ≤ d) (hm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hh : ∀ A ∈ F, A.card = m → ∀ B ∈ F, B.card = m+1 → z ∉ B →
      (A \ B).card < d → (movesIn F m B).card ≤ (A \ B).card) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine local_moves_shadow (z := z) hd hne hac hv
    (fun A ha => by have := hr A ha;omega) ?_
  intro A ha B hb hlt hc D hs hd' hz
  have := hr _ ha
  have := hr _ hb
  have he := eq_of_subset_of_card_le hs (by omega)
  subst D
  have hA : A.card = m := by omega
  rw [hA]
  exact hh A ha hA B hb (by omega) hz hc

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.extension_test
#print axioms VCShadow.FieldProof.overlap_test
#print axioms VCShadow.FieldProof.local_moves_shadow
#print axioms VCShadow.FieldProof.adjacent_moves_shadow
