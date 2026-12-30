import BlockMixed
import LocalInduction

/-!
# An equivalent residual problem with no admissible projection

The descent counts used points and can lower the dimension. The
ambient finite type stays fixed. Neither a least-dimension assumption
nor an externally supplied lower-dimensional theorem is needed.
-/
namespace VCShadow.High
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {d : ℕ}

structure Core (d : ℕ) (F : Finset (Finset α)) : Prop extends ResidualFamily d F where
  unsplit : ∀ E, ¬ Split d F E
  concentration : ∀ Z : Finset α,
    (∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d-1 → ∃ i ∈ A \ B, i ∈ Z) →
    ∃ A ∈ F, (A \ Z).card < d-1 ∧ 3 ≤ (A ∩ Z).card

theorem smaller_core (h : ResidualFamily d F) (hs : Smaller d F) : Core d F := by
  have hd := h.dimension
  refine ⟨h,fun _ hE => ?_,fun _ hh => ?_⟩
  · exact (hE.strict hs (by omega) h.ac h.vc h.large).ne h.tight.equal
  exact necessary_concentration (by omega) h.tight.nonempty h.ac h.vc h.large h.tight.equal.ge
    h.not_layer hh

theorem descend_core (h : ResidualFamily d F) :
    ∃ k ≤ d, ∃ G : Finset (Finset α), (usedPoints G).card ≤ (usedPoints F).card ∧ Core k G := by
  generalize hn : (usedPoints F).card = n
  induction n using Nat.strong_induction_on generalizing d F with
  | h n ih =>
    by_cases hs : Smaller d F
    · exact ⟨d,le_rfl,F,hn.le,smaller_core h hs⟩
    unfold Smaller at hs
    push Not at hs
    obtain ⟨k,hk,hkd,G,hG,hne,hac,hv,hl,hbad⟩ := hs
    obtain ⟨H,hh,ht⟩ := exists_tight hk hne hl hbad.le
    have hnot : ¬ Layer k H := by
      rintro ⟨r,Q,hr,hq,he⟩
      have hhg : Layer k G := ⟨r,Q,hr,hq,eq_of_layer_subset hac hv hr hq (he ▸ hh)⟩
      exact hbad.ne (layer_eq_card hhg).symm
    have hres := ht.residual hk (hac.subfamily hh) (subfamily_vc hv hh) (hl.subfamily hh) hnot
    have hsub : usedPoints H ⊆ usedPoints G := by
      intro i hi
      obtain ⟨B,hb,hiB⟩ := mem_used.mp hi
      exact in_used (hh hb) hiB
    have hc := (card_le_card hsub).trans_lt (hG.trans_eq hn)
    obtain ⟨k',hkk,K,hK,hcore⟩ := ih _ hc hres rfl
    exact ⟨k',hkk.trans hkd,K,hK.trans hc.le,hcore⟩

theorem conjecture_iff_no_core : Conjecture ↔
    ¬ ∃ n d : ℕ, ∃ F : Finset (Finset (Fin n)), Core d F := by
  rw [conjecture_iff_no_residual]
  constructor
  · rintro h ⟨n,d,G,hc⟩
    exact h ⟨n,d,G,hc.toResidualFamily⟩
  rintro h ⟨n,d,G,hg⟩
  obtain ⟨k,_,K,_,hk⟩ := descend_core hg
  exact h ⟨n,k,K,hk⟩

theorem solves_three_iff_no_projection_core :
    SolvesAt α 3 ↔ ¬ ∃ G : Finset (Finset α), ResidualFamily 3 G ∧
      ∀ E ⊂ usedPoints G, E.Nonempty → ¬ IsAC (traces E G) := by
  constructor
  · rintro h ⟨G,hg,_⟩
    exact hg.not_layer ((h G hg.tight.nonempty hg.ac hg.vc hg.large).2.mp hg.tight.equal)
  intro h G hn ha hv hl
  by_cases hlt : G.card < (shadow 3 G).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  obtain ⟨H,hh,ht⟩ := exists_tight (by decide) hn hl (le_of_not_gt hlt)
  have hL : Layer 3 H := by
    by_contra hnot
    obtain ⟨k,hk,K,_,hc⟩ := descend_core (ht.residual (by decide) (ha.subfamily hh)
      (subfamily_vc hv hh) (hl.subfamily hh) hnot)
    have he := le_antisymm hk hc.toResidualFamily.three_le
    subst k
    exact h ⟨K,hc.toResidualFamily,fun E he' hE hP => hc.unsplit E (split_three hE he' hP)⟩
  obtain ⟨r,Q,hr,hq,hH⟩ := hL
  have hLG : Layer 3 G := ⟨r,Q,hr,hq,eq_of_layer_subset ha hv hr hq (hH ▸ hh)⟩
  exact ⟨(layer_eq_card hLG).le,fun _ => hLG,layer_eq_card⟩

end VCShadow.High
#print axioms VCShadow.High.descend_core
#print axioms VCShadow.High.conjecture_iff_no_core
#print axioms VCShadow.High.solves_three_iff_no_projection_core
