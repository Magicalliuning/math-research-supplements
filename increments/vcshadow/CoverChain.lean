import CoverLifts

/-!
# Every other pair cover descends with the exchange family

The covers form a set of unordered pairs. The two endpoints may
belong to several of them. A lift at a point outside a second cover
shows that the second cover is inherited.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F C : Finset (Finset α)}
    {P : Finset α} {m k : ℕ} {x y z : α}

def Covers (m : ℕ) (F C : Finset (Finset α)) : Prop :=
  ∀ P ∈ C, P.card = 2 ∧ ∀ A ∈ upper m F, ∃ x ∈ P, x ∈ A

theorem Covers.pair (h : Covers m F C) (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hp : ({x,y} : Finset α) ∈ C) : PairCover m F x y := by
  intro A ha
  rcases hr A ha with he | he
  · exact Or.inl he
  obtain ⟨w,hw,hwa⟩ := (h _ hp).2 A (upper_iff.mpr ⟨ha,by omega⟩)
  exact Or.inr ⟨he,by
    rcases mem_insert.mp hw with rfl | hh
    · exact Or.inl hwa
    exact Or.inr ((mem_singleton.mp hh) ▸ hwa)⟩

theorem Covers.lower (h : Covers m F C) (hac : IsAC F) (hxy : x ≠ y) :
    Covers (m-1) (twins x y F) (C.erase {x,y}) := by
  intro P hp
  obtain ⟨hn,hp'⟩ := mem_erase.mp hp
  obtain ⟨hc,hh⟩ := h _ hp'
  refine ⟨hc,?_⟩
  intro T ht
  obtain ⟨ht',htc⟩ := upper_iff.mp ht
  obtain ⟨hx,hy,h1,h2⟩ := twins_lift hac ht'
  have aux (w : α) (hw : w ∉ P) (hwt : w ∉ T) (hf : insert w T ∈ F) :
      ∃ i ∈ P, i ∈ T := by
    obtain ⟨i,hi,hi'⟩ := hh _ (upper_iff.mpr
      ⟨hf,by rw [card_insert_of_notMem hwt];omega⟩)
    exact ⟨i,hi,(mem_insert.mp hi').resolve_left (fun he => hw (he ▸ hi))⟩
  by_cases hxp : x ∈ P
  · have hyp : y ∉ P := fun hh' => hn (eq_of_subset_of_card_le
      (show ({x,y} : Finset α) ⊆ P from insert_subset_iff.mpr
        ⟨hxp,singleton_subset_iff.mpr hh'⟩)
      (by rw [hc,card_pair hxy])).symm
    exact aux y hyp hy h2
  exact aux x hxp hx h1

variable [Fintype α]

theorem two_covers_shadow (hk : 1 ≤ k) (hm : k+2 ≤ m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hyz : y ≠ z)
    (h : PairCover m F x y) (h' : PairCover m F x z) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  have hl : Large (k+1) F := fun A ha => hm.trans (h.minimum A ha)
  by_cases hh : y = x
  · exact h.no_upper_swap hk (by omega) hne hac hv hl
      (fun _ ht => (((twins_iff hac).mp ht).2.2.2.2 hh.symm).elim)
  by_cases hlt : F.card < (shadow (k+1) F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  by_cases hn : Layer (k+1) F
  · exact ⟨(layer_eq_card hn).le,fun _ => hn,layer_eq_card⟩
  obtain ⟨hd,hbad,hno⟩ := h.descent hk hm hne hac hv (le_of_not_gt hlt) hn
  have hlow := adjacent_shadow (r := m-1) (x := z) hk hd (twins_ac hac x y)
    (double_vc (project_vc hv x) y) (twins_rank hac hl x y) (by
      have he := h.common_lower hac h' hh hyz
      rwa [Nat.sub_add_cancel (show 1 ≤ m by omega)])
  exact (hno (hlow.2.mp (le_antisymm hlow.1 hbad))).elim

theorem PairCover.few_exceptions (h : PairCover m F x y) (hk : 1 ≤ k) (hm : k+2 ≤ m)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ k+1)
    (hc : ((upper m F).nonMemberSubfamily x).card ≤ 2*m) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  by_cases hlt : F.card < (shadow (k+1) F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  by_cases hn : Layer (k+1) F
  · exact ⟨(layer_eq_card hn).le,fun _ => hn,layer_eq_card⟩
  obtain ⟨hd,hbad,hno⟩ := h.descent hk hm hne hac hv (le_of_not_gt hlt) hn
  have hle := (PairCover.upper_injection (m := m) (x := x) (y := y) hac).trans hc
  have hlow := adjacent_few_upper hk (show k < m-1 by omega) hd (twins_ac hac x y)
    (double_vc (project_vc hv x) y) (fun A ha => by
      rw [Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact h.lower_ranks hac ha) (by omega)
  exact (hno (hlow.2.mp (le_antisymm hlow.1 hbad))).elim

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Covers.lower
#print axioms VCShadow.FieldProof.two_covers_shadow
#print axioms VCShadow.FieldProof.PairCover.few_exceptions
