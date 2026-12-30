import LeastAnchor
import DropRelays

/-!
# No large layer can saturate a one-coordinate projection

If the projection has a full extremal layer, every projected row
meets its support in at least the layer rank. An antichain there
containing the layer must equal it. If it also covers the projected
shadow, every original member has complement of size at most d+1.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G P : Finset (Finset α)}
    {x : α} {A Q : Finset α} {r d : ℕ}

theorem layer_meet (hv : P.vcDim ≤ d) (hr : d < r) (hq : Q.card = r+d)
    (hsub : Q.powersetCard r ⊆ P) (ha : A ∈ P) : r ≤ (Q ∩ A).card := by
  by_contra! hlt
  have := card_sdiff_add_card_inter Q A
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show d+1 ≤ (Q \ A).card by omega)
  have hh : P.Shatters S := by
    intro T ht
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨A,ha,disjoint_iff_inter_eq_empty.mp (subset_sdiff.mp hs).2⟩
    obtain ⟨B,hb,he⟩ := layer_nonempty_trace hr hq (hs.trans sdiff_subset) hc ht hn
    exact ⟨B,hsub hb,he⟩
  have := hh.card_le_vcDim.trans hv
  omega

theorem projected_size (hl : Large d F) (x : α) (ha : A ∈ project x F) :
    d ≤ A.card := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
  have := hl _ hb
  rw [card_erase_eq_ite]
  split <;> omega

theorem no_projected_layer (h : ResidualFamily d F) (hx : x ∈ usedPoints F)
    (hsub : G ⊆ project x F) (hL : Layer d G)
    (hs : shadow d (project x F) ⊆ shadow d G) : False := by
  obtain ⟨r,Q,hr,hq,hg⟩ := hL
  rw [hg] at hsub hs
  have hd := h.dimension
  have hU : usedPoints (project x F) ⊆ Q := by
    intro i hi
    obtain ⟨V,hv,hiv⟩ := mem_used.mp hi
    obtain ⟨T,hit,ht,hc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hiv)
      (by rw [card_singleton];omega) (projected_size h.large x hv)
    obtain ⟨_,W,hw,htw⟩ := mem_shadow.mp (hs (mem_shadow.mpr ⟨hc,V,hv,ht⟩))
    exact (mem_powersetCard.mp hw).1 (htw (singleton_subset_iff.mp hit))
  have hc := card_le_card hU
  rw [project_support,card_erase_of_mem hx] at hc
  obtain ⟨B,hb,C,_,_,hlt,hh⟩ := h.middle
  have hrB := (layer_meet (project_vc h.vc x) hr hq hsub
    (show B.erase x ∈ project x F from mem_image_of_mem _ hb)).trans
    (card_le_card (inter_subset_right.trans (erase_subset x B)))
  omega

theorem project_cheaper (hac : IsAC F) (hx : x ∈ usedPoints F) :
    cost (project x F) < cost F := by
  have hi : Set.InjOn (fun A : Finset α => A.erase x) F :=
    card_image_iff.mp (ac_project hac x)
  unfold cost project
  rw [sum_image hi]
  obtain ⟨A,ha,hxa⟩ := mem_used.mp hx
  exact sum_lt_sum (fun _ _ => card_le_card (erase_subset _ _))
    ⟨A,ha,card_erase_lt_of_mem hxa⟩

theorem Least.projected_layer [Fintype α] (h : Least d F) (hx : x ∈ usedPoints F)
    (hg : G ⊆ project x F) (hn : G.Nonempty) (ha : IsAC G) (hl : Large d G)
    (hb : (shadow d G).card ≤ G.card) : Layer d G := by
  by_contra hno
  have hd := h.toResidualFamily.dimension
  obtain ⟨H,hH,hres⟩ := residual_below (by omega) hn ha
    (subfamily_vc (project_vc h.vc x) hg) hl hb hno
  have hs := support_sub (hH.trans hg)
  rw [project_support] at hs
  have hle := h.minimal H hres (card_le_card (hs.trans (erase_subset _ _)))
  exact (project_cheaper h.ac hx).not_ge (hle.trans (cost_mono (hH.trans hg)))

end VCShadow.Descent
#print axioms VCShadow.Descent.no_projected_layer
#print axioms VCShadow.Descent.Least.projected_layer
