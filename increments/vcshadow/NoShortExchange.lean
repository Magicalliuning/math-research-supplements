import MissingCross

/-! Both lower-gap cases at a pair missing exactly two extensions are impossible. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {x y : α} {U X : Finset α} {r : ℕ}

theorem TwoHole.no_near_layer (h : TwoHole F x y) : ¬ NearLayer (twins x y F) := by
  rintro (⟨s,V,hs,hv,he⟩ | ⟨s,Z,hs,hv,hZ,he⟩)
  · have hc := h.layer_covers_thirds hs hv he
    have hV := h.many.trans (card_le_card hc)
    apply h.no_cover
    intro S hS hsc
    exact almost_layer_covers (X := ∅) hv (hS.trans hc) (by omega)
      (by rw [he];exact sdiff_subset)
  · let V := usedPoints (twins x y F)
    change V.card = s+2 at hv
    change Z ∈ V.powersetCard s at hZ
    change twins x y F = V.powersetCard s \ {Z} at he
    have hcl : V.powersetCard 2 ⊆ twins x y (shadow 3 F) := by
      intro E hE
      obtain ⟨hsV,hc⟩ := mem_powersetCard.mp hE
      obtain ⟨A,ha,hEA⟩ := almost_layer_covers (X := Z) hv hsV
        (show E.card < s by omega) he.symm.subset
      exact shadow_twins h.fails.ac x y (mem_shadow.mpr ⟨hc,A,ha,hEA⟩)
    have hcount : (twins x y F).card + 1 = (V.powersetCard 2).card := by
      rw [he,← card_singleton Z,card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hZ),
        card_powersetCard,card_powersetCard,hv]
      exact Nat.choose_symm_add
    have h1 : (extraPairs F x y V).card ≤ 1 := by
      have := card_sdiff_add_card_eq_card hcl
      have := h.swap_bound.2
      unfold extraPairs
      omega
    have hc : thirds F x y ⊆ V := by
      intro v hv'
      by_contra hh
      have := (h.extra_count hv' hh).trans ((card_filter_le _ _).trans h1)
      omega
    have hV := h.many.trans (card_le_card hc)
    exact h.no_cover fun _ hS hsc =>
      almost_layer_covers (X := Z) hv (hS.trans hc) (by omega) he.symm.subset

theorem TwoHole.exact_gap (h : TwoHole F x y) :
    (twins x y F).Nonempty ∧
    (shadow 2 (twins x y F)).card = (twins x y F).card + 2 ∧
    shadow 2 (twins x y F) = twins x y (shadow 3 F) ∧
    (cut x y F).card = (cut x y (shadow 3 F)).card + 2 := by
  obtain ⟨hne,hupper⟩ := h.swap_bound
  have hs : shadow 2 (twins x y F) ⊆ twins x y (shadow 3 F) :=
    shadow_twins h.fails.ac x y
  have hlow : (twins x y F).card + 2 ≤ (shadow 2 (twins x y F)).card := by
    by_contra! hlt
    exact h.no_near_layer (all_gap_one_classify hne (twins_ac h.fails.ac x y)
      (double_vc (project_vc h.fails.vc x) y) (twins_rank h.fails.ac h.fails.large x y)
      (by omega))
  have hcnt := card_le_card hs
  have := cut_identity h.fails.ac x y
  have := cut_identity (shadow_ac 3 F) x y
  have := h.tight.equal
  exact ⟨hne,by omega,eq_of_subset_of_card_le hs (by omega),by omega⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.TwoHole.no_near_layer
#print axioms VCShadow.Sections.TwoHole.exact_gap
