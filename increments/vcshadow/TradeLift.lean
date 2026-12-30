import TradeFacet

/-!
# Lifting the signed facet vector at equality

All d-faces used in the construction lie in one member of the family.
At most r points of their union are outside the specified (d+1)-face.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {r d : ℕ} {B T Y E : Finset α} {j : α}

theorem Level.outside_zero (h : Level K r F) (hsc : GoodScalars K d) (hr : r ≤ d)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hy : Y.card ≤ r) (μ : F → K)
    (h0 : incidence K r F μ = 0)
    (hsupp : ∀ S, moment (incidence K d F μ) S ≠ 0 → S ⊆ E ∪ Y) :
    moment μ E = 0 := by
  refine sum_eq_zero ?_
  intro A _
  by_cases he : E ⊆ A.val
  · rw [if_pos he,eq_empty_moment (μ := μ) hac hv A ?_,
      h.lower_zero hsc hr h0 (show (∅ : Finset α).card ≤ r by simp)]
    intro S hs _ hc
    rcases le_or_gt S.card r with hle | hgt
    · exact h.lower_zero hsc hr h0 hle
    refine h.two_zero hsc hr h0 hc ?_
    by_contra hne
    have hsy : S ⊆ Y := fun _ hi => (mem_union.mp (hsupp S hne hi)).resolve_left
      (fun hiE => (mem_sdiff.mp (hs hi)).2 (he hiE))
    exact hgt.not_ge ((card_le_card hsy).trans hy)
  rw [if_neg he]

theorem Level.facet (h : Level K r F) (hsc : GoodScalars K d) (hr : r < d)
    (hl : ∀ A ∈ F, d + r + 1 ≤ A.card) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (he : F.card = (shadow d F).card) (hef : insert j T ∈ shadow (d+1) F)
    (hj : j ∉ T) (hb : B ⊆ T) (hne : B.Nonempty) :
    ∃ P, B ⊆ P ∧ P ⊆ T ∧ r < P.card ∧ ∃ μ : F → K,
      moment μ T = 1 ∧ moment μ (insert j T) = 0 ∧
      (∀ S, B ⊆ S → S ⊆ insert j T → ¬ P ⊆ S → moment μ S = 0) ∧
      (∀ S, P ⊆ S → S.card ≤ d → ¬ S ⊆ T → moment μ S = 0) := by
  obtain ⟨hc,A,ha,hea⟩ := mem_shadow.mp hef
  have hT : T.card = d := by rw [card_insert_of_notMem hj] at hc;omega
  have hrY : r ≤ (A \ insert j T).card := by
    rw [card_sdiff_of_subset hea,hc]
    have := hl A ha
    omega
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq hrY
  obtain ⟨hya,hd⟩ := subset_sdiff.mp hY
  have hh : InHull F (insert j T ∪ Y) := ⟨A,ha,union_subset hea hya⟩
  obtain ⟨P,hbp,hpt,hpc,v,h0,h1,hs,hi,ho⟩ :=
    facet_trade K hT hj hb hne hr hy hd.symm hh
  obtain ⟨μ,hvμ,hlow⟩ := h.lift_kernel hsc hr
    (fun A ha => Nat.le_of_succ_le (hl A ha)) hac hv he v h0
  have heq : moment μ (insert j T) = 0 :=
    h.outside_zero hsc hr.le hac hv hy.le μ hlow (by rw [hvμ];exact hs)
  have htf : T ∈ shadow d F :=
    mem_shadow.mpr ⟨hT,A,ha,(subset_insert _ _).trans hea⟩
  have ht1 : moment μ T = 1 := by
    have he' : moment μ T = v ⟨T,htf⟩ := congrFun hvμ ⟨T,htf⟩
    exact he'.trans ((moment_member v (shadow_ac _ _) ⟨T,htf⟩).symm.trans h1)
  refine ⟨P,hbp,hpt,hpc,μ,ht1,heq,?_,?_⟩
  · intro S hbs hse hn
    have hsz := card_lt_card (show S ⊂ insert j T from
      ⟨hse,fun hh => hn (hpt.trans ((subset_insert _ _).trans hh))⟩)
    refine h.two_zero hsc hr.le hlow (by omega) ?_
    rw [hvμ]
    exact by_contra fun hx => hn (hi S hbs hse hx).1
  intro S hps hsz hn
  refine h.two_zero hsc hr.le hlow hsz ?_
  rw [hvμ]
  exact by_contra fun hx => hn (ho S hps hx)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Level.facet
