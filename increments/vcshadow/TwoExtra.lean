import OverlapCover

/-!
# Two extra rows outside a private (d+2)-face
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {U X Y B C D : Finset α} {d : ℕ}

theorem Tight.two_extra (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hb : B ∈ F)
    (hu : U ⊆ B) (hc : U.card = d+2) (hp : ∀ A ∈ F, U ⊆ A → A = B)
    (hC : C ∈ larger d F) (hx : X ⊆ C) (hxc : X.card = d+1)
    (hnx : ¬ X ⊆ U) (hex' : Recorded F U X)
    (hD : D ∈ larger d F) (hy : Y ⊆ D) (hyc : Y.card = d+1)
    (hny : ¬ Y ⊆ U) (hey : Recorded F U Y)
    (hne : X ≠ Y) (hxy : Recorded F X Y) :
    d+4 ≤ (larger d F).card := by
  let L := bottom d F
  let J := insert X (insert Y L)
  have hs : L ⊆ F := filter_subset _ _
  have hout {R A : Finset α} (ha : A ∈ larger d F) (hr : R ⊆ A) (hrc : R.card = d+1) :
      R ∉ L := by
    intro hm
    rw [hac R (hs hm) _ (mem_filter.mp ha).1 hr] at hrc
    exact (mem_filter.mp ha).2.ne hrc.symm
  have hnY := hout hD hy hyc
  have hnX : X ∉ insert Y L := fun hm => hout hC hx hxc ((mem_insert.mp hm).resolve_left hne)
  have hj : J.card = L.card + 1 + 1 := by
    unfold J
    rw [card_insert_of_notMem hnX,card_insert_of_notMem hnY]
  have h1 := adjoin_one hv hyc hy (mem_filter.mp hD).1 (H := L)
    (fun _ hr => (mem_filter.mp hr).2) (fun R hr => ⟨R,hs hr,rfl⟩)
    (bottom_independent hac hv)
  have hr1 (R : Finset α) (hr : R ∈ insert Y L) : R.card = d+1 := by
    rcases mem_insert.mp hr with rfl | hr'
    · exact hyc
    · exact (mem_filter.mp hr').2
  have h2 : Function.Injective (incidence d J) := by
    refine adjoin_one hv hxc hx (mem_filter.mp hC).1 hr1 ?_ h1
    intro R hr
    rcases mem_insert.mp hr with rfl | hr'
    · exact hxy
    · exact ⟨R,hs hr',rfl⟩
  have h3 := adjoin_facets hv hc hu hb (ht.free_face hd hl hb hu hp)
    (H := J) (by
      intro R hr
      rcases mem_insert.mp hr with rfl | hr'
      · exact hxc
      · exact hr1 _ hr')
    (by
      intro R hr
      rcases mem_insert.mp hr with rfl | hr'
      · exact hex'
      rcases mem_insert.mp hr' with rfl | hr''
      · exact hey
      · exact ⟨R,hs hr'',rfl⟩) h2
  have hdis : Disjoint J (U.powersetCard (d+1)) := by
    refine disjoint_left.mpr ?_
    intro R hr hr'
    obtain ⟨hru,hrc⟩ := mem_powersetCard.mp hr'
    rcases mem_insert.mp hr with rfl | hm
    · exact hnx hru
    rcases mem_insert.mp hm with rfl | hm'
    · exact hny hru
    rw [hac R (hs hm') B hb (hru.trans hu)] at hrc
    have := card_le_card hu
    omega
  have hsub : shadow d (J ∪ U.powersetCard (d+1)) ⊆ shadow d F := by
    intro T hT
    obtain ⟨htc,R,hr,htr⟩ := mem_shadow.mp hT
    rcases mem_union.mp hr with hm | hm
    · rcases mem_insert.mp hm with rfl | hh
      · exact mem_shadow.mpr ⟨htc,C,(mem_filter.mp hC).1,htr.trans hx⟩
      rcases mem_insert.mp hh with rfl | hh'
      · exact mem_shadow.mpr ⟨htc,D,(mem_filter.mp hD).1,htr.trans hy⟩
      · exact mem_shadow.mpr ⟨htc,R,hs hh',htr⟩
    · exact mem_shadow.mpr ⟨htc,B,hb,htr.trans ((mem_powersetCard.mp hm).1.trans hu)⟩
  have hle := (card_le_shadow_of_injective h3).trans (card_le_card hsub)
  rw [card_union_of_disjoint hdis,hj,facets_size hc,← ht.equal,← split_count hl] at hle
  unfold L at hle
  omega

theorem Tight.two_from_other (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hb : B ∈ F)
    (hu : U ⊆ B) (hc : U.card = d+2) (hp : ∀ A ∈ F, U ⊆ A → A = B)
    (hC : C ∈ larger d F) (hint : (U ∩ C).card ≤ d) :
    d+4 ≤ (larger d F).card := by
  obtain ⟨hcf,hcb⟩ := mem_filter.mp hC
  obtain ⟨P,hip,hpc,hpcard⟩ := exists_subsuperset_card_eq
    (show U ∩ C ⊆ C from inter_subset_right) hint (by omega)
  have hps : P ∈ shadow d (F.erase C) := by
    rw [ht.erase_shadow hd hl hcf]
    exact mem_shadow.mpr ⟨hpcard,C,hcf,hpc⟩
  obtain ⟨_,A,ha,hpa⟩ := mem_shadow.mp hps
  obtain ⟨haC,haf⟩ := mem_erase.mp ha
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (fun h => haC (hac _ hcf _ haf h).symm)
  obtain ⟨hxc,hxa⟩ := mem_sdiff.mp hx
  have hxp : x ∉ P := fun h => hxa (hpa h)
  have hX : insert x P ⊆ C := insert_subset_iff.mpr ⟨hxc,hpc⟩
  have hcX : (insert x P).card = d+1 := by rw [card_insert_of_notMem hxp,hpcard]
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr (show ¬ C ⊆ insert x P from
    fun h => by have := card_le_card h; omega)
  obtain ⟨hyc,hyX⟩ := mem_sdiff.mp hy
  have hY : insert y P ⊆ C := insert_subset_iff.mpr ⟨hyc,hpc⟩
  have hcY : (insert y P).card = d+1 := by
    rw [card_insert_of_notMem (fun h => hyX (mem_insert_of_mem h)),hpcard]
  have aux (R : Finset α) (hs : R ⊆ C) (hpr : P ⊆ R) (hr : R.card = d+1) :
      (¬ R ⊆ U) ∧ Recorded F U R := by
    refine ⟨fun h => ?_,C,hcf,Subset.antisymm
      (subset_inter inter_subset_left (hip.trans hpr)) (inter_subset_inter Subset.rfl hs)⟩
    have := card_le_card (subset_inter h hs)
    omega
  obtain ⟨hnx,hex'⟩ := aux _ hX (subset_insert _ _) hcX
  obtain ⟨hny,hey⟩ := aux _ hY (subset_insert _ _) hcY
  refine ht.two_extra hd hac hv hl hb hu hc hp hC hX hcX hnx hex' hC hY hcY hny hey
    (fun h => hyX (h.symm ▸ mem_insert_self _ _)) ⟨A,haf,?_⟩
  ext i
  have h1 : i ∈ P → i ∈ A := fun h => hpa h
  have h2 : i = x → i ∉ A := by rintro rfl; exact hxa
  have h3 : i = x → i ∉ P := by rintro rfl; exact hxp
  have h4 : i = x → i ≠ y := by
    rintro rfl rfl
    exact hyX (mem_insert_self _ _)
  simp only [mem_inter,mem_insert]
  tauto

end VCShadow
#print axioms VCShadow.Tight.two_from_other
