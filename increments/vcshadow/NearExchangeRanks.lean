import FarThreeBound

/-!
# Local rank rigidity from the one-unit projection estimate

At any co-occurring pair, every joint member has the size of a
single lift of the near-complete exchange layer.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {A B : Finset α} {x y : α}

theorem equal_close (hr : CrossDistance 2 F) (ha : A ∈ F) (hb : B ∈ F)
    (h : min A.card B.card ≤ (A ∩ B).card + 1) : A.card = B.card := by
  rcases lt_trichotomy A.card B.card with hh | hh | hh
  · have := hr A ha B hb hh
    have := card_sdiff_add_card_inter A B
    omega
  · exact hh
  have := hr B hb A ha hh
  have he := card_sdiff_add_card_inter B A
  rw [inter_comm] at he
  omega

theorem rank_of_near (ht : Tight 3 F) (hac : IsAC F) (hl : Large 3 F)
    (hr : CrossDistance 2 F) (hxy : x ≠ y)
    (hgap : (twins x y (shadow 3 F)).card ≤ (shadow 2 (twins x y F)).card+1)
    {s : ℕ} (hs : 3 ≤ s)
    (hh : ∀ S ⊆ usedPoints (twins x y F), S.card < s →
      ∃ T ∈ twins x y F, T.card = s ∧ S ⊆ T)
    (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A) :
    A.card = s+1 := by
  let V := (A.erase x).erase y
  have hsub : V ⊆ usedPoints (twins x y F) :=
    tail_sub_support ht hac hl hxy ha hx hy hgap
  have hvc : V.card + 2 = A.card := by
    unfold V
    have := card_erase_add_one (show y ∈ A.erase x from mem_erase.mpr ⟨hxy.symm,hy⟩)
    have := card_erase_add_one hx
    omega
  obtain ⟨S,hsv,hsc⟩ := exists_subset_card_eq (show min V.card (s-1) ≤ V.card from min_le_left _ _)
  obtain ⟨T,ht',htc,hst⟩ := hh S (hsv.trans hsub) (by omega)
  obtain ⟨hxT,_,hT,_⟩ := twins_lift hac ht'
  have hxs : x ∉ S := fun h => hxT (hst h)
  have hsa : S ⊆ A := hsv.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hc := card_le_card (subset_inter (insert_subset_iff.mpr ⟨hx,hsa⟩)
    (insert_subset_insert x hst))
  rw [card_insert_of_notMem hxs] at hc
  have he := equal_close hr ha hT (by rw [card_insert_of_notMem hxT];omega)
  rwa [card_insert_of_notMem hxT,htc] at he

variable [Fintype α]

theorem far_pair_size (ht : Tight 3 F) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hr : CrossDistance 2 F) (ha : A ∈ F) (hb : B ∈ F)
    (hc : 2 ≤ (A ∩ B).card) : A.card = B.card := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hc
  obtain ⟨hia,hib⟩ := mem_inter.mp hi
  obtain ⟨hja,hjb⟩ := mem_inter.mp hj
  have hedge : j ∈ nbr i F := mem_nbr.mpr ⟨hij.symm,A,ha,hia,hja⟩
  obtain ⟨hD,hgap⟩ := far_near_exchange ht hac hv hl hr hedge
  obtain ⟨s,hs,hh⟩ := near_fills hD
  have h1 := rank_of_near ht hac hl hr hij hgap hs hh ha hia hja
  have h2 := rank_of_near ht hac hl hr hij hgap hs hh hb hib hjb
  exact h1.trans h2.symm

theorem far_uniform (ht : Tight 3 F) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hr : CrossDistance 2 F) : ∃ m, ∀ A ∈ F, A.card = m := by
  obtain ⟨B,hB⟩ := ht.nonempty
  let G := F.filter (fun A => A.card = B.card)
  have hg : G ⊆ F := filter_subset _ _
  have hn : G.Nonempty := ⟨B,mem_filter.mpr ⟨hB,rfl⟩⟩
  refine ⟨B.card,?_⟩
  intro A ha
  by_contra he
  have hss : G ⊂ F := ⟨hg,fun hsub => he (mem_filter.mp (hsub ha)).2⟩
  obtain ⟨T,hT,hT'⟩ := ht.crossing hss hn
  obtain ⟨hc,X,hx,htx⟩ := mem_shadow.mp hT
  obtain ⟨_,Y,hy,hty⟩ := mem_shadow.mp hT'
  obtain ⟨hyF,hyG⟩ := mem_sdiff.mp hy
  have hle := card_le_card (subset_inter htx hty)
  have hh := far_pair_size ht hac hv hl hr (hg hx) hyF (by omega)
  exact hyG (mem_filter.mpr ⟨hyF,hh.symm.trans (mem_filter.mp hx).2⟩)

theorem far_three_shadow (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hr : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → 2 ≤ (A \ B).card) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) := by
  by_cases hlt : F.card < (shadow 3 F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight (by decide : 1 ≤ 3) hne hl (le_of_not_gt hlt)
  have hA := hac.subfamily hg
  have hV := subfamily_vc hv hg
  have hL := hl.subfamily hg
  obtain ⟨m,hm⟩ := far_uniform ht hA hV hL
    (fun A ha B hb => hr A (hg ha) B (hg hb))
  obtain ⟨s,Q,hs,hq,hG⟩ :=
    (uniform_shadow (by decide : 1 ≤ 3) ht.nonempty hA hV hL hm).2.mp ht.equal
  have hLayer : Layer 3 F :=
    ⟨s,Q,hs,hq,eq_of_layer_subset hac hv hs hq (hG ▸ hg)⟩
  exact ⟨(layer_eq_card hLayer).le,fun _ => hLayer,layer_eq_card⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.far_pair_size
#print axioms VCShadow.FieldProof.far_uniform
#print axioms VCShadow.FieldProof.far_three_shadow
