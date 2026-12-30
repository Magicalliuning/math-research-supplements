import FarMarked
import MissingCross

/-!
# Rank uniformity at any pair with at most one unit of exchange loss

Every point in a joint member lies on at least two exchange edges of
the actual triple shadow. The exchange layer, even with one omission,
therefore covers the rest of each joint member.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y z : α} {A S W : Finset α} {s : ℕ}

theorem two_edges_at_member (ht : Tight 3 F) (hac : IsAC F) (hl : Large 3 F)
    (hxy : x ≠ y) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hzA : z ∈ A) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ S ∈ twins x y (shadow 3 F), ∃ T ∈ twins x y (shadow 3 F),
      S ≠ T ∧ z ∈ S ∧ z ∈ T := by
  have hm : ({x,y,z} : Finset α) ∈ shadow 3 (F.erase A) := by
    rw [ht.erase_shadow (by decide) hl ha]
    exact mem_shadow.mpr ⟨by rw [card_insert_of_notMem
      (show x ∉ ({y,z} : Finset α) by simp [hxy,hzx.symm]),card_pair hzy.symm],
      A,ha,insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hzA⟩⟩⟩
  obtain ⟨_,B,hb,hsub⟩ := mem_shadow.mp hm
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  simp only [insert_subset_iff,singleton_subset_iff] at hsub
  obtain ⟨hxb,hyb,hzb⟩ := hsub
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ B from
    fun h => hne (hac A ha B hb' h).symm)
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ A from fun h => hne (hac B hb' A ha h))
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
  have hiz : i ≠ z := fun e => hib (e.symm ▸ hzb)
  have hjz : j ≠ z := fun e => hja (e.symm ▸ hzA)
  have h1 := edge_after hxy ha hx hy hzA hzx hzy hia
    (fun e => hib (e.symm ▸ hxb)) (fun e => hib (e.symm ▸ hyb)) hiz
  have h2 := edge_after hxy hb' hxb hyb hzb hzx hzy hjb
    (fun e => hja (e.symm ▸ hx)) (fun e => hja (e.symm ▸ hy)) hjz
  refine ⟨_,h1,_,h2,?_,mem_insert_self _ _,mem_insert_self _ _⟩
  intro he
  have hin : i ∈ ({z,j} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  exact hib ((mem_singleton.mp ((mem_insert.mp hin).resolve_left hiz)).symm ▸ hjb)

theorem tail_sub_support (ht : Tight 3 F) (hac : IsAC F) (hl : Large 3 F)
    (hxy : x ≠ y) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hgap : (twins x y (shadow 3 F)).card ≤ (shadow 2 (twins x y F)).card+1) :
    (A.erase x).erase y ⊆ usedPoints (twins x y F) := by
  let D := twins x y F
  let K := twins x y (shadow 3 F)
  have hsub : shadow 2 D ⊆ K := shadow_twins hac x y
  have hc : (K \ shadow 2 D).card ≤ 1 := by
    have h1 := card_sdiff_add_card_eq_card hsub
    change K.card ≤ (shadow 2 D).card+1 at hgap
    omega
  intro i hi
  obtain ⟨hiy,hi'⟩ := mem_erase.mp hi
  obtain ⟨hix,hia⟩ := mem_erase.mp hi'
  obtain ⟨T,hT,U,hU,hne,hit,hiu⟩ :=
    two_edges_at_member ht hac hl hxy ha hx hy hia hix hiy
  by_contra hn
  have hh (E : Finset α) (he : E ∈ K) (hiE : i ∈ E) : E ∈ K \ shadow 2 D := by
    refine mem_sdiff.mpr ⟨he,?_⟩
    intro h
    obtain ⟨_,B,hb,hs⟩ := mem_shadow.mp h
    exact hn (in_used hb (hs hiE))
  exact hne (card_le_one.mp hc _ (hh T hT hit) _ (hh U hU hiu))

theorem near_fills (h : NearLayer F) :
    ∃ s : ℕ, 3 ≤ s ∧ ∀ S ⊆ usedPoints F, S.card < s → ∃ B ∈ F, B.card = s ∧ S ⊆ B := by
  rcases h with ⟨r,Q,hr,hq,hf⟩ | ⟨r,X,hr,hq,hx,hf⟩
  · refine ⟨r,hr,?_⟩
    rw [hf,layer_points hr hq]
    intro S hs hc
    obtain ⟨B,hb,hbq,hc'⟩ := exists_subsuperset_card_eq hs hc.le (by omega)
    exact ⟨B,mem_powersetCard.mpr ⟨hbq,hc'⟩,hc',hb⟩
  refine ⟨r,hr,?_⟩
  intro S hs hc
  obtain ⟨B,hb,hbs⟩ := almost_layer_covers (X := X) hq hs hc hf.symm.subset
  have hbc := (mem_powersetCard.mp (mem_sdiff.mp (hf.subset hb)).1).2
  exact ⟨B,hb,hbc,hbs⟩

variable [Fintype α]

theorem far_near_exchange (ht : Tight 3 F) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hr : CrossDistance 2 F) (hy : y ∈ nbr x F) :
    NearLayer (twins x y F) ∧
      (twins x y (shadow 3 F)).card ≤ (shadow 2 (twins x y F)).card+1 := by
  have hcut : (cut x y F).card ≤ (cut x y (shadow 3 F)).card+1 := by
    rw [cut_as_trace,cut_as_trace]
    exact far_three_traces hac hv hl hr _
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have h3 := ht.equal
  have h4 := two_shadow_twins (by decide) ht hac hl hy
  have h5 : (shadow 2 (twins x y F)).card ≤ (twins x y (shadow 3 F)).card :=
    card_le_card (shadow_twins hac x y)
  have hne : (twins x y F).Nonempty := card_pos.mp (by omega)
  have hd := twins_ac hac x y
  have hv' := double_vc (project_vc hv x) y
  have hl' := twins_rank hac hl x y
  have h6 := (dimension_two_shadow hne hd hv' hl').1
  exact ⟨all_gap_one_classify hne hd hv' hl' (by omega),by omega⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.tail_sub_support
#print axioms VCShadow.FieldProof.far_near_exchange
