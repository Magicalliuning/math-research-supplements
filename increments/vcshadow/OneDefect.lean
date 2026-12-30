import AlmostPair

/-! The only remaining exchange counts at a full-codegree pair in dimension three. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {x y : α}

theorem through_pair_defect (h : ResidualFamily 3 F) (hp : ThroughPair F x y) :
    let D := twins x y F
    let K := twins x y (shadow 3 F)
    D.Nonempty ∧ IsAC D ∧ D.vcDim ≤ 2 ∧ Large 2 D ∧
    shadow 2 D = K ∧ D.card + 1 = K.card ∧
    (cut x y F).card = (cut x y (shadow 3 F)).card + 1 ∧
    ¬ (rest x y F).powersetCard 2 ⊆ K := by
  let D := twins x y F
  let K := twins x y (shadow 3 F)
  have hac := twins_ac h.ac x y
  have hvc : D.vcDim ≤ 2 := double_vc (project_vc h.vc x) y
  have hl : Large 2 D := twins_rank h.ac h.large x y
  have hsub : shadow 2 D ⊆ K := shadow_twins h.ac x y
  have he1 := cut_identity h.ac x y
  have he2 := cut_identity (shadow_ac 3 F) x y
  have he3 := h.tight.equal
  have he4 := through_pair_slack h.ac h.vc h.large hp
  have hk : 2 ≤ K.card := two_shadow_twins (by decide) h.tight h.ac h.large hp.1
  have hle : K.card ≤ D.card+1 := by unfold K D;omega
  have hne : D.Nonempty := card_pos.mp (by omega)
  have hin : ¬ (rest x y F).powersetCard 2 ⊆ K := by
    intro hall
    have hh := through_hub hp hall
    exact h.not_layer ((hub_shadow h.tight.nonempty h.ac h.vc h.large hh).2.mp h.tight.equal)
  obtain ⟨h2,hif⟩ := dimension_two_shadow hne hac hvc hl
  have hlt : D.card < (shadow 2 D).card := by
    refine lt_of_le_of_ne h2 ?_
    intro he
    obtain ⟨s,Q,hs,hq,hD⟩ := hif.mp he
    have hsh : shadow 2 D = Q.powersetCard 2 := by
      rw [hD,layer_shadow hs.le (by omega)]
    have hone : (K \ shadow 2 D).card ≤ 1 := by
      have hcnt := card_sdiff_add_card_eq_card hsub
      omega
    have hcover : rest x y F ⊆ Q := by
      intro z hz
      obtain ⟨S,hS,T,hT,hst,hzs,hzt⟩ := two_neighbors h.tight h.ac h.large hp hz
      by_contra hzq
      have hbad (A : Finset α) (ha : A ∈ K) (hzA : z ∈ A) :
          A ∈ K \ shadow 2 D := mem_sdiff.mpr ⟨ha,fun hh =>
        hzq ((mem_powersetCard.mp (hsh ▸ hh)).1 hzA)⟩
      exact hst (card_le_one.mp hone _ (hbad _ hS hzs) _ (hbad _ hT hzt))
    apply hin
    intro R hr
    apply hsub
    rw [hsh]
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hr).1.trans hcover,
      (mem_powersetCard.mp hr).2⟩
  have he := eq_of_subset_of_card_le hsub (hle.trans hlt)
  have hcount := card_le_card hsub
  have he' : D.card+1 = K.card := by omega
  refine ⟨hne,hac,hvc,hl,he,he',?_,hin⟩
  unfold K D at he'
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.through_pair_defect
