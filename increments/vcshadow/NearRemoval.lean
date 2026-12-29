import FanNine
import Mathlib.Combinatorics.SetFamily.LYM

/-! A point deletion rule for antichains within one of the pair shadow. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {u v : α} {Q : Finset α}

theorem ac_sperner (hac : IsAC F) :
    F.card ≤ (usedPoints F).card.choose ((usedPoints F).card / 2) := by
  obtain ⟨G,f,hfg,_⟩ := full_representative F
  have ha : IsAntichain (· ⊆ ·) (G : Set (Finset (Fin (usedPoints F).card))) := by
    intro A hA B hB hne hs
    have h1 := relabel_mem (f := f) (show A ∈ G from hA)
    have h2 := relabel_mem (f := f) (show B ∈ G from hB)
    rw [hfg] at h1 h2
    exact hne (map_injective f (hac _ h1 _ h2 (map_subset_map.mpr hs)))
  have he : G.card = F.card := (relabel_size f G).symm.trans (congrArg card hfg)
  simpa only [Fintype.card_fin,he] using ha.sperner

theorem small_ac (hac : IsAC F) (h : (usedPoints F).card ≤ 3) :
    F.card ≤ 3 := by
  apply (ac_sperner hac).trans
  exact (Nat.choose_le_choose _ h).trans ((Nat.choose_le_middle _ 3).trans (by decide))

theorem link_min (hl : Large 2 F) (u : α) : Large 1 (F.memberSubfamily u) := by
  intro A ha
  have h := hl _ (mem_memberSubfamily.mp ha).1
  rw [card_insert_of_notMem (mem_memberSubfamily.mp ha).2] at h
  omega

theorem omit_sub (F : Finset (Finset α)) (u : α) : F.nonMemberSubfamily u ⊆ F :=
  fun _ h => (mem_nonMemberSubfamily.mp h).1

theorem omit_project (F : Finset (Finset α)) (u : α) :
    F.nonMemberSubfamily u ⊆ project u F :=
  fun _ h => mem_project.mpr ⟨(mem_nonMemberSubfamily.mp h).2,
    Or.inl (mem_nonMemberSubfamily.mp h).1⟩

theorem nonedge_sub (hn : v ∉ nbr u F) :
    nbr u F ⊆ ((usedPoints F).erase u).erase v := by
  intro i hi
  exact mem_erase.mpr ⟨fun h => hn (h ▸ hi),
    mem_erase.mpr ⟨(mem_nbr.mp hi).1,(mem_filter.mp hi).1⟩⟩

theorem nbr_omit (hn : v ∉ nbr u F) (hne : u ≠ v) :
    nbr u (F.nonMemberSubfamily v) = nbr u F := by
  ext i
  simp only [mem_nbr,mem_nonMemberSubfamily]
  constructor
  · rintro ⟨hi,A,⟨ha,_⟩,hu,ha'⟩
    exact ⟨hi,A,ha,hu,ha'⟩
  · rintro ⟨hi,A,ha,hu,ha'⟩
    exact ⟨hi,A,⟨ha,fun hv => hn (mem_nbr.mpr ⟨hne.symm,A,ha,hu,hv⟩)⟩,hu,ha'⟩

theorem near_delete (hgap : (shadow 2 F).card ≤ F.card+1)
    (h : (F.memberSubfamily u).card ≤ (nbr u F).card) :
    (shadow 2 (F.nonMemberSubfamily u)).card ≤ (F.nonMemberSubfamily u).card+1 := by
  have := pair_count u F
  have := card_memberSubfamily_add_card_nonMemberSubfamily u F
  have := card_le_card (shadow_mono (d := 2) (omit_project F u))
  omega

theorem near_rows [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hu : u ∈ usedPoints F)
    (hex : (F.nonMemberSubfamily u).Nonempty) :
    (nbr u F).card ≤ (F.memberSubfamily u).card := by
  by_contra! h
  have := pair_count u F
  have := card_memberSubfamily_add_card_nonMemberSubfamily u F
  have := card_le_card (shadow_mono (d := 2) (omit_project F u))
  obtain ⟨hle,hiff⟩ := dimension_two_shadow hex (hac.subfamily (omit_sub _ _))
    (subfamily_vc hv (omit_sub _ _)) (hl.subfamily (omit_sub _ _))
  obtain ⟨r,Q,hr,hq,he⟩ := hiff.mp (by omega)
  have heq : F = F.nonMemberSubfamily u := by
    rw [he]
    exact eq_of_layer_subset hac hv hr hq (by rw [← he]; exact omit_sub _ _)
  obtain ⟨A,ha,hua⟩ := mem_used.mp hu
  exact (mem_nonMemberSubfamily.mp (show A ∈ F.nonMemberSubfamily u from heq ▸ ha)).2 hua

theorem near_degree [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hu : u ∈ usedPoints F)
    (hex : (F.nonMemberSubfamily u).Nonempty) : 3 ≤ (nbr u F).card := by
  have hm := near_rows hac hv hl hgap hu hex
  obtain ⟨A,ha,hua⟩ := mem_used.mp hu
  have hA := hl A ha
  have hs : A.erase u ⊆ nbr u F := fun i hi => mem_nbr.mpr
    ⟨(mem_erase.mp hi).1,A,ha,hua,(mem_erase.mp hi).2⟩
  have := card_erase_add_one hua
  have := card_le_card hs
  by_contra! h
  have he : (nbr u F).card = 2 := by omega
  have hsub : F.memberSubfamily u ⊆ {nbr u F} := by
    intro B hb
    have hs' := in_used hb
    rw [link_support] at hs'
    exact mem_singleton.mpr (eq_of_subset_of_card_le hs' (he.le.trans (link_min hl u B hb)))
  have hh := card_le_card hsub
  rw [card_singleton] at hh
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.near_degree
