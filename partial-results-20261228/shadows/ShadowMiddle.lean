import ShadowComplementRule

/-!
# The minimum middle layer and arbitrary upper layers

If every member either has size d+1 or misses at most d points of Q,
both parts of the shadow conjecture hold. In particular the conclusion
holds without extra shape conditions on at most 2d+2 used points.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {F : Finset (Finset α)} {Q E S : Finset α} {d : ℕ}

theorem Middle.covers (h : Middle d (d+1) F Q) (hd : 1 ≤ d)
    (hq : 2*(d+1) ≤ Q.card) (hbig : ∃ B ∈ F, d+1 < B.card)
    (hs : S ⊆ Q) (hc : S.card ≤ d+1) :
    ∃ B ∈ F, d+1 < B.card ∧ S ⊆ B := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨B, hb, hl⟩ := hbig
    exact ⟨B,hb,hl,empty_subset _⟩
  | @insert x S hx ih =>
    obtain ⟨hxq,hsq⟩ := insert_subset_iff.mp hs
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨B,hb,hbl,hsb⟩ := ih hsq (by omega)
    obtain ⟨Y,hsy,hyb,hyc⟩ := exists_subsuperset_card_eq hsb
      (by omega : S.card ≤ d+1) (by omega)
    have hy : Y ∈ shadow (d+1) F := mem_shadow.mpr ⟨hyc,B,hb,hyb⟩
    have hn : Y ∉ F := by
      intro hyt
      have he := h.ac Y hyt B hb hyb
      rw [he] at hyc
      omega
    have hsub : insert x Y ⊆ Q := insert_subset_iff.mpr ⟨hxq, hyb.trans (h.supp B hb)⟩
    have hcard : (insert x Y).card ≤ Q.card-d := by
      by_cases hxy : x ∈ Y
      · rw [insert_eq_of_mem hxy]; omega
      · rw [card_insert_of_notMem hxy]; omega
    obtain ⟨C,hyc',hcq,hcc⟩ := exists_subsuperset_card_eq hsub hcard (by omega)
    have hcod : (Q \ C).card = d := by rw [card_sdiff_of_subset hcq,hcc]; omega
    obtain ⟨D,hdF,hcd⟩ := h.above hd hq hy hn ((subset_insert _ _).trans hyc') hcq hcod
    have hdc := card_le_card hcd
    exact ⟨D,hdF,by omega,((insert_subset_insert x hsy).trans hyc').trans hcd⟩

theorem Middle.no_mixing (h : Middle d (d+1) F Q) (hd : 1 ≤ d)
    (hq : 2*(d+1) ≤ Q.card) (hbig : ∃ B ∈ F, d+1 < B.card) :
    ∀ A ∈ F, d+1 < A.card := by
  intro A ha
  by_contra! hn
  obtain ⟨B,hb,hl,hab⟩ := h.covers hd hq hbig (h.supp A ha) hn
  have he := h.ac A ha B hb hab
  rw [he] at hn
  omega

theorem first_middle_and_upper (hs : ∀ B ∈ F, B ⊆ Q)
    (hlevels : ∀ B ∈ F, d+1 < B.card → (Q \ B).card ≤ d)
    (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hq : Q.card ≤ 2*d+1
  · exact short_ground_shadow hs hq hd hne hac hvc hsize
  have hbnd := mixed_upper_bound hs
    (fun A ha B hb hlt => hlevels B hb ((hsize A ha).trans_lt hlt)) hac hsize hvc
  refine ⟨hbnd, ?_, layer_eq_card⟩
  intro he
  have h : Middle d (d+1) F Q := ⟨hac,hvc,Nat.lt_succ_self _,hsize,hs,hlevels,he⟩
  by_cases hbig : ∃ B ∈ F, d+1 < B.card
  · have hup := h.no_mixing hd (by omega) hbig
    have hstrict : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (Q \ B).card < d := by
      intro A ha B hb hlt
      have hc := hlevels A ha (hup A ha)
      have hsub := card_le_card (hs B hb)
      rw [card_sdiff_of_subset (hs A ha)] at hc
      rw [card_sdiff_of_subset (hs B hb)]
      omega
    exact (mixed_upper_shadow hs hstrict hd hne hac hvc hsize).2.mp he
  · have hunif : ∀ A ∈ F, A.card = d+1 := by
      intro A ha
      exact le_antisymm (le_of_not_gt (fun ht => hbig ⟨A,ha,ht⟩)) (hsize _ ha)
    exact (uniform_shadow hd hne hac hvc hsize hunif).2.mp he

theorem support_two_more (hs : ∀ B ∈ F, B ⊆ Q)
    (hq : Q.card ≤ 2*d+2) (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  apply first_middle_and_upper hs _ hd hne hac hvc hsize
  intro B hb hlt
  rw [card_sdiff_of_subset (hs B hb)]
  omega

end VCShadow
