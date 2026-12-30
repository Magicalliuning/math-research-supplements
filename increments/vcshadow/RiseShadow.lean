import RiseLifting

/-!
# Close increases must avoid every pair across a split of each member

This is unconditional for any nonlayer family at weak overflow. A
separate sufficient condition only compares pairs of different sizes.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {Q A B : Finset α} {d k m : ℕ} {x y : α}

def CrossDistance (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → d ≤ (A \ B).card

omit [Fintype α] in
theorem CrossDistance.safe (h : CrossDistance d F) (Q : Finset α) : Safe d F Q := by
  intro R _ hR
  obtain ⟨⟨i,hi⟩,t,ht,hg⟩ := hR
  obtain ⟨U,hu,V,hv,hl,_,hc,_⟩ := (hg i hi).close
  exact ht.not_ge ((h U hu V hv hl).trans hc)

omit [Fintype α] in
theorem cross_distance_traces (h : CrossDistance d F) (hv : F.vcDim ≤ d)
    (hl : ∀ A ∈ F, d ≤ A.card) (Q : Finset α) :
    (traces Q F).card ≤ (traces Q (shadow d F)).card :=
  (h.safe Q).traces_le hv hl

theorem cross_distance_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (h : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → d ≤ (A \ B).card) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) :=
  (CrossDistance.safe h univ).classify hd hne hac hv hl

omit [Fintype α] in
theorem Rising.lower_size (h : Rising d F Q) (hac : IsAC F)
    (hl : ∀ A ∈ F, m ≤ A.card) :
    ∃ t, 0 < t ∧ t < d ∧ m+1 ≤ Q.card + t ∧ ∀ z ∈ Q, Rise F Q t z := by
  obtain ⟨⟨i,hi⟩,t,ht,hh⟩ := h
  obtain ⟨U,hu,V,hv,hui,he,hc,hlt⟩ := hh i hi
  have h1 := card_sdiff_add_card_inter U Q
  rw [inter_comm] at h1
  have h2 := card_le_card (show Q ∩ V ⊆ Q from inter_subset_left)
  rw [he,card_insert_of_notMem (by simp [hui])] at h2
  have hp : 0 < (U \ Q).card := by
    apply card_pos.mpr
    apply sdiff_nonempty.mpr
    intro hsub
    have huv : U ⊆ V := by
      intro j hj
      exact (mem_inter.mp (he.symm.subset (mem_insert_of_mem (mem_inter.mpr ⟨hsub hj,hj⟩)))).2
    exact hlt.ne (congrArg card (hac U hu V hv huv))
  exact ⟨t,by omega,ht,by have := hl _ hu;omega,hh⟩

theorem failure_rises (hk : 1 ≤ k) (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hbad : (shadow (k+1) F).card ≤ F.card) (hn : ¬ Layer (k+1) F) (hb : B ∈ F) :
    ∃ C ⊂ B, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ B \ C,
      ∃ Q, x ∉ Q ∧ y ∉ Q ∧ Rising (k+1) F Q := by
  by_contra! hh
  have hconn : ConnectedOn B (SafePair (k+1) F) := by
    intro C hc hne
    obtain ⟨i,hi,j,hj,hno⟩ := hh C hc hne
    refine ⟨i,hi,j,hj,?_⟩
    intro Q hq hQ
    have hxi : i ∉ Q := fun h' => notMem_erase _ _ (mem_erase.mp (hq h')).2
    have hyj : j ∉ Q := fun h' => notMem_erase _ _ (hq h')
    exact hno Q hxi hyj hQ
  have he := safe_connected hconn hk hac hv hl hb
  exact hn (he.2.mp (le_antisymm he.1 hbad))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.cross_distance_traces
#print axioms VCShadow.FieldProof.cross_distance_shadow
#print axioms VCShadow.FieldProof.failure_rises
