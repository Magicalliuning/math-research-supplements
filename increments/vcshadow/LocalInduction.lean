import LocalLower
import TopGap

/-!
# Short differences below d-1 suffice for the hitting hypothesis

This proves both conclusions with no bound on the number of ranks.
The auxiliary stability result uses the stronger threshold d.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {Z : Finset α} {d k : ℕ}

theorem protected_near (α : Type*) [DecidableEq α] [Fintype α] (d : ℕ) (hd : 2 ≤ d) :
    ProtectedNear α d := by
  induction d, hd using Nat.le_induction with
  | base => exact protected_near_two α
  | succ k hk ih =>
    intro G W hn ha hv hl hr hg
    have h := LocalFrame.of_gap hk hn ha hv hl hr hg ih
    exact Lubell.small_complement_gap_one (by omega) hn ha hl (fun _ hb => h.lower hb) hg

theorem protected_gap_one (hd : 2 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hout : ∀ A ∈ F, d-1 ≤ (A \ Z).card)
    (hhit : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d →
      ∃ i ∈ A \ B, i ∈ Z) (hg : (shadow d F).card ≤ F.card+1) :
    ∃ r, d < r ∧ (usedPoints F).card = r+d ∧ F ⊆ (usedPoints F).powersetCard r ∧
      ((usedPoints F).powersetCard r \ F).card ≤ 1 :=
  protected_near α d hd F Z hne hac hv hl
    ⟨fun A ha => by have := hout A ha;omega,hhit⟩ hg

theorem retained_shadow (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hout : ∀ A ∈ F, d-1 ≤ (A \ Z).card)
    (hhit : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d-1 →
      ∃ i ∈ A \ B, i ∈ Z) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  cases d with
  | zero => omega
  | succ k =>
    by_cases hk : 2 ≤ k
    · have hr : Retained k F Z := ⟨hout,hhit⟩
      exact hr.step hk hne hac hv hl (protected_near α k hk)
    refine last_distance_shadow hd hne hac hv hl ?_
    intro A ha B hb hlt
    have := card_pos.mpr (sdiff_nonempty.mpr (show ¬ A ⊆ B from
      fun hs => hlt.ne (congrArg card (hac A ha B hb hs))))
    omega

theorem necessary_concentration (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F)
    (hhit : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < d-1 →
      ∃ i ∈ A \ B, i ∈ Z) :
    ∃ A ∈ F, (A \ Z).card < d-1 ∧ 3 ≤ (A ∩ Z).card := by
  by_contra! hno
  have hout (A : Finset α) (ha : A ∈ F) : d-1 ≤ (A \ Z).card := by
    by_contra! hh
    have := hno A ha hh
    have := card_sdiff_add_card_inter A Z
    have := hl A ha
    omega
  have he := retained_shadow hd hne hac hv hl hout hhit
  exact hn (he.2.mp (le_antisymm he.1 hbad))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.protected_near
#print axioms VCShadow.FieldProof.protected_gap_one
#print axioms VCShadow.FieldProof.retained_shadow
#print axioms VCShadow.FieldProof.necessary_concentration
