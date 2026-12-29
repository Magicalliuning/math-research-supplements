import StrongCubes

/-! A large projected member of an extremal family lies on a full cube
if every face of the specified size is shattered. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {S T A B R : Finset α} {x y : α} {d : ℕ}

def Through (F : Finset (Finset α)) (R : Finset α) (d : ℕ) : Prop :=
  ∃ T A, T.card = d ∧ Cube F T A ∧ ∃ P ⊆ T, A ∪ P = R

theorem extremal_through [Fintype α] (he : F.card = F.shatterer.card)
    (hv : F.vcDim ≤ d) (hall : shadow d F ⊆ F.shatterer) (hr : R ∈ F)
    (hc : d ≤ R.card) : Through F R d := by
  by_contra hn
  have hk (T : Finset α) (ht : T ∈ F.shatterer) : Strong (F.erase R) T := by
    have hs := mem_shatterer.mp ht
    obtain ⟨A,hd,hA⟩ := extremal_strong he hs
    by_cases hh : ∃ P ⊆ T, A ∪ P = R
    · obtain ⟨P,hp,heq⟩ := hh
      have hr' : R ⊆ A ∪ T := heq ▸ (union_subset_union Subset.rfl hp)
      obtain ⟨U,htu,hu,huc⟩ := exists_subsuperset_card_eq
        (show T ⊆ A ∪ T from subset_union_right) (hs.card_le_vcDim.trans hv)
        (hc.trans (card_le_card hr'))
      have hsu := mem_shatterer.mp (hall (mem_shadow.mpr ⟨huc,A ∪ T,hA T Subset.rfl,hu⟩))
      obtain ⟨D,hD,hd'⟩ := extremal_strong he hsu
      refine Strong.sub (T := U) ?_ htu
      exact ⟨D,hD,fun V hv' => mem_erase.mpr
        ⟨fun he' => hn ⟨U,D,huc,⟨hD,hd'⟩,V,hv',he'⟩,hd' V hv'⟩⟩
    · exact ⟨A,hd,fun P hp => mem_erase.mpr ⟨fun h => hh ⟨P,hp,h⟩,hA _ hp⟩⟩
  have := strong_card hk
  have := card_erase_add_one hr
  omega

theorem projected_lift (ha : A ∈ cut x y F) :
    ∃ D ∈ F, A ⊆ D ∧ D ⊆ insert x (insert y A) := by
  obtain ⟨D,hd,rfl⟩ := in_cut.mp ha
  refine ⟨D,hd,(erase_subset _ _).trans (erase_subset _ _),?_⟩
  intro i hi
  simp only [mem_insert,mem_erase]
  tauto

theorem twin_below (hac : IsAC F) (hr : R ∈ twins x y F)
    (ha : A ∈ cut x y F) (hs : A ⊂ R) : insert x (insert y A) ∈ F := by
  obtain ⟨hxr,hyr,hx,hy,_⟩ := (twins_iff hac).mp hr
  obtain ⟨D,hd,had,hda⟩ := projected_lift ha
  have hrd : ¬ R ⊆ D := by
    intro hh
    apply hs.2
    intro i hi
    rcases mem_insert.mp (hda (hh hi)) with e | hh'
    · exact (hxr (e ▸ hi)).elim
    rcases mem_insert.mp hh' with e | h
    · exact (hyr (e ▸ hi)).elim
    · exact h
  have hxd : x ∈ D := by
    by_contra hn
    have hsub : D ⊆ insert y R := by
      intro i hi
      have h := (mem_insert.mp (hda hi)).resolve_left (fun e => hn (e ▸ hi))
      exact insert_subset_insert _ hs.1 h
    exact hrd ((hac _ hd _ hy hsub).symm ▸ subset_insert _ _)
  have hyd : y ∈ D := by
    by_contra hn
    have hsub : D ⊆ insert x R := by
      intro i hi
      rcases mem_insert.mp (hda hi) with e | h
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem (hs.1 ((mem_insert.mp h).resolve_left (fun e => hn (e ▸ hi))))
    exact hrd ((hac _ hd _ hx hsub).symm ▸ subset_insert _ _)
  have he := Subset.antisymm hda (insert_subset_iff.mpr ⟨hxd,insert_subset_iff.mpr ⟨hyd,had⟩⟩)
  exact he ▸ hd

theorem twin_above (hac : IsAC F) (hr : R ∈ twins x y F)
    (ha : A ∈ cut x y F) (hs : R ⊂ A) : A ∈ F := by
  obtain ⟨hxr,hyr,hx,hy,_⟩ := (twins_iff hac).mp hr
  obtain ⟨D,hd,had,hda⟩ := projected_lift ha
  have hrd := hs.1.trans had
  have hxa : x ∉ A := by
    obtain ⟨T,_,rfl⟩ := in_cut.mp ha
    exact fun h => notMem_erase x T (mem_erase.mp h).2
  have hya : y ∉ A := (mem_project.mp ha).1
  have hxd : x ∉ D := by
    intro h
    have he := hac _ hx _ hd (insert_subset_iff.mpr ⟨h,hrd⟩)
    rw [← he] at had
    exact hs.2 fun i hi => (mem_insert.mp (had hi)).resolve_left (fun e => hxa (e ▸ hi))
  have hyd : y ∉ D := by
    intro h
    have he := hac _ hy _ hd (insert_subset_iff.mpr ⟨h,hrd⟩)
    rw [← he] at had
    exact hs.2 fun i hi => (mem_insert.mp (had hi)).resolve_left (fun e => hya (e ▸ hi))
  have he : A = D := Subset.antisymm had (by
    intro i hi
    have h := (mem_insert.mp (hda hi)).resolve_left (fun e => hxd (e ▸ hi))
    exact (mem_insert.mp h).resolve_left (fun e => hyd (e ▸ hi)))
  exact he.symm ▸ hd

end VCShadow.Sections
