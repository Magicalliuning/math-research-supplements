import NearCutGeneral

/-!
# Redundant extensions at near equality

One row deletion can remove at most one shadow face. In particular
a pair inside an actual member always has a second joint member.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k : ℕ} {A B S T : Finset α} {x y z : α}

theorem StableFrame.other (h : StableFrame k F) (ha : A ∈ F)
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

theorem StableFrame.second (h : StableFrame k F) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A) :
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

theorem StableFrame.two_swaps (h : StableFrame k F) (hy : y ∈ nbr x F) :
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

theorem StableFrame.near (h : StableFrame k F) (hs : NearStatement α k)
    (hy : y ∈ nbr x F) : NearComplete k (twins x y F) := by
  have h1 := h.swaps x y
  have h2 := h.two_swaps hy
  have h3 := card_le_card (shadow_twins (k := k) h.ac x y)
  exact hs _ (card_pos.mp (by omega)) (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_rank h.ac h.large x y)
    (h.sep.exchange h.ac x y) (by omega)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.StableFrame.near
