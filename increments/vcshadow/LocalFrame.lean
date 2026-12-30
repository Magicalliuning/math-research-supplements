import ShieldedLast

/-!
# One-unit estimates restricted to pairs outside a hitting set

The two forms of induction put the single unit in the global gap or
in the projection gap. Only pairs disjoint from Z are used.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {Z : Finset α}
    {k : ℕ} {A B W S T : Finset α} {x y z : α}

def ProtectedNear (α : Type*) [DecidableEq α] (k : ℕ) : Prop :=
  ∀ (F : Finset (Finset α)) (Z : Finset α), F.Nonempty → IsAC F → F.vcDim ≤ k →
    Large k F → Protected k F Z → (shadow k F).card ≤ F.card+1 → NearComplete k F

structure LocalFrame (k : ℕ) (F : Finset (Finset α)) (Z : Finset α) : Prop where
  two : 2 ≤ k
  ac : IsAC F
  vc : F.vcDim ≤ k+1
  large : Large (k+1) F
  nonempty : F.Nonempty
  sep : Retained k F Z
  strict : ∀ G ⊂ F, G.Nonempty → G.card < (shadow (k+1) G).card
  gap : (shadow (k+1) F).card ≤ F.card+1
  swaps : ∀ x ∉ Z, ∀ y ∉ Z,
    (twins x y (shadow (k+1) F)).card ≤ (twins x y F).card+1
  prev : ProtectedNear α k

theorem LocalFrame.of_tight [Fintype α] (hk : 2 ≤ k) (ht : Tight (k+1) F)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (hr : Retained k F Z)
    (hp : ProtectedNear α k) : LocalFrame k F Z := by
  have he := ht.equal
  refine ⟨hk,hac,hv,hl,ht.nonempty,hr,ht.strict,by omega,?_,hp⟩
  intro i hi j hj
  have hh : (cut i j F).card ≤ (cut i j (shadow (k+1) F)).card + 1 := by
    rw [cut_as_trace,cut_as_trace]
    exact (hr.bound hv hl (subset_erase.mpr
      ⟨subset_erase.mpr ⟨subset_univ _,hi⟩,hj⟩)).trans (card_insert_le _ _)
  have := cut_identity hac i j
  have := cut_identity (shadow_ac (k+1) F) i j
  omega

theorem LocalFrame.of_gap [Fintype α] (hk : 2 ≤ k) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hr : Protected (k+1) F Z) (hg : (shadow (k+1) F).card ≤ F.card+1)
    (hp : ProtectedNear α k) : LocalFrame k F Z := by
  have hs : Retained k F Z :=
    ⟨fun A ha => by have := hr.outside A ha;omega,fun A ha B hb hlt hh =>
      hr.hit A ha B hb hlt (by omega)⟩
  refine ⟨hk,hac,hv,hl,hne,hs,?_,hg,?_,hp⟩
  · intro G hsub hn
    have hh := hr.sub hsub.1
    have he := protected_shadow (by omega) hn (hac.subfamily hsub.1)
      (subfamily_vc hv hsub.1) (hl.subfamily hsub.1) hh.outside hh.hit
    refine lt_of_le_of_ne he.1 ?_
    intro heq
    obtain ⟨s,Q,hr',hq,hG⟩ := he.2.mp heq
    exact hsub.2 ((eq_of_layer_subset hac hv hr' hq (hG ▸ hsub.1)).trans hG.symm).subset
  intro i hi j hj
  have hcut := hr.good hv hl hi hj
  unfold GoodProjection at hcut
  have := cut_identity hac i j
  have := cut_identity (shadow_ac (k+1) F) i j
  omega

theorem LocalFrame.erase (h : LocalFrame k F Z) (ha : A ∈ F) :
    (shadow (k+1) F \ shadow (k+1) (F.erase A)).card ≤ 1 := by
  have hk := h.two
  have hw (S : Finset α) (hs : S ∈ A.powersetCard (k+1)) :
      S ∈ shadow (k+1) F := mem_shadow.mpr
    ⟨(mem_powersetCard.mp hs).2,A,ha,(mem_powersetCard.mp hs).1⟩
  have hcount := card_le_card hw
  rw [card_powersetCard] at hcount
  have hge := choose_floor (by omega : 1 ≤ k+1) (by have := h.large A ha;omega : 1+(k+1) ≤ A.card)
  rw [Nat.choose_one_right] at hge
  have hgap := h.gap
  have hm := h.large A ha
  have he := card_erase_add_one ha
  have hstrict := h.strict _ (erase_ssubset ha) (card_pos.mp (by omega))
  have hsub : shadow (k+1) (F.erase A) ⊆ shadow (k+1) F := shadow_mono (erase_subset _ _)
  have := card_sdiff_add_card_eq_card hsub
  omega

theorem LocalFrame.cross (h : LocalFrame k F Z) (hs : G ⊂ F) (hn : G.Nonempty) :
    ∃ T ∈ shadow (k+1) G, T ∈ shadow (k+1) (F \ G) := by
  have hsum := card_sdiff_add_card_eq_card hs.1
  have hlt := card_lt_card hs
  have hp := card_pos.mpr hn
  have hst : F \ G ⊂ F := ⟨sdiff_subset,fun hh =>
    (show (F \ G).card < F.card by omega).not_ge (card_le_card hh)⟩
  have h1 := h.strict _ hs hn
  have h2 := h.strict _ hst (card_pos.mp (by omega))
  have hsub := union_subset (shadow_mono (d := k+1) hs.1)
    (shadow_mono (G := F) (show F \ G ⊆ F from sdiff_subset))
  have := card_le_card hsub
  have := card_union_add_card_inter (shadow (k+1) G) (shadow (k+1) (F \ G))
  have := h.gap
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 <
    (shadow (k+1) G ∩ shadow (k+1) (F \ G)).card by omega)
  exact ⟨T,mem_inter.mp ht⟩

theorem LocalFrame.other (h : LocalFrame k F Z) (ha : A ∈ F)
    (hs : S ⊆ A) (ht : T ⊆ A) (hc : S.card = k+1) (hc' : T.card = k+1)
    (hne : S ≠ T) : ∃ B ∈ F, B ≠ A ∧ (S ⊆ B ∨ T ⊆ B) := by
  by_contra hn
  have h1 : S ∉ shadow (k+1) (F.erase A) := by
    intro hh
    obtain ⟨_,U,hu,hsu⟩ := mem_shadow.mp hh
    exact hn ⟨U,(mem_erase.mp hu).2,(mem_erase.mp hu).1,Or.inl hsu⟩
  have h2 : T ∉ shadow (k+1) (F.erase A) := by
    intro hh
    obtain ⟨_,U,hu,htu⟩ := mem_shadow.mp hh
    exact hn ⟨U,(mem_erase.mp hu).2,(mem_erase.mp hu).1,Or.inr htu⟩
  exact hne (card_le_one.mp (h.erase ha) S
    (mem_sdiff.mpr ⟨mem_shadow.mpr ⟨hc,A,ha,hs⟩,h1⟩) T
    (mem_sdiff.mpr ⟨mem_shadow.mpr ⟨hc',A,ha,ht⟩,h2⟩))

theorem LocalFrame.second (h : LocalFrame k F Z) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A) :
    ∃ B ∈ F, B ≠ A ∧ x ∈ B ∧ y ∈ B := by
  have hk := h.two
  have hA := h.large _ ha
  have hs : ({x,y} : Finset α) ⊆ A :=
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  obtain ⟨U,hu,hua,hc⟩ := exists_subsuperset_card_eq hs
    (card_le_two.trans (by omega : 2 ≤ k)) (by omega)
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (A \ U).card by
    rw [card_sdiff_of_subset hua];omega)
  obtain ⟨hiA,hiU⟩ := mem_sdiff.mp hi
  obtain ⟨hjA,hjU⟩ := mem_sdiff.mp hj
  have hn : insert i U ≠ insert j U := fun he =>
    hij ((mem_insert.mp (he.subset (mem_insert_self _ _))).resolve_right hiU)
  obtain ⟨B,hb,hba,hh⟩ := h.other ha (insert_subset_iff.mpr ⟨hiA,hua⟩)
    (insert_subset_iff.mpr ⟨hjA,hua⟩) (by rw [card_insert_of_notMem hiU,hc])
    (by rw [card_insert_of_notMem hjU,hc]) hn
  have hsub : U ⊆ B := hh.elim (fun hs' => (subset_insert _ _).trans hs')
    (fun hs' => (subset_insert _ _).trans hs')
  exact ⟨B,hb,hba,hsub (hu (mem_insert_self _ _)),
    hsub (hu (mem_insert_of_mem (mem_singleton_self _)))⟩

theorem LocalFrame.two_swaps (h : LocalFrame k F Z) (hy : y ∈ nbr x F) :
    2 ≤ (twins x y (shadow (k+1) F)).card := by
  obtain ⟨hne,A,ha,hxa,hya⟩ := mem_nbr.mp hy
  obtain ⟨B,hb,hba,hxb,hyb⟩ := h.second ha hxa hya
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ B from
    fun hs => hba (h.ac A ha B hb hs).symm)
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ A from fun hs => hba (h.ac B hb A ha hs))
  obtain ⟨hza,hzb⟩ := mem_sdiff.mp hz
  obtain ⟨hwb,hwa⟩ := mem_sdiff.mp hw
  have hk := h.two
  obtain ⟨S,hs,_,hzs⟩ := twin_through (by omega : 1 ≤ k) h.large hne.symm ha hxa hya hza
    (fun e => hzb (e.symm ▸ hxb)) (fun e => hzb (e.symm ▸ hyb))
  obtain ⟨T,ht,htb,_⟩ := twin_through (by omega : 1 ≤ k) h.large hne.symm hb hxb hyb hwb
    (fun e => hwa (e.symm ▸ hxa)) (fun e => hwa (e.symm ▸ hya))
  exact one_lt_card.mpr ⟨S,hs,T,ht,fun he => hzb (htb (he ▸ hzs))⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LocalFrame.of_gap
#print axioms VCShadow.FieldProof.LocalFrame.two_swaps
