import ShadowEndRanks

/-! Low moments force all traces in the support of a signed distribution. -/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {Q : Finset α} {F : Finset (Finset α)} {d : ℕ}

def TraceSafe (d : ℕ) (Q : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.card = d+1 → Q \ A ∈ F → ¬ (shadow (d+1) F).Shatters A

theorem null_active {f : Q.powersetCard (d+1) → ℚ}
    (hz : ∀ S : Finset α, S.card ≤ d → moment f S = 0)
    (hs : ∀ X : Q.powersetCard (d+1), f X ≠ 0 → X.val ∈ shadow (d+1) F)
    (T : Q.powersetCard (d+1)) (ht : f T ≠ 0) :
    (shadow (d+1) F).Shatters T.val := by
  intro P hp
  obtain ⟨X,hx,he⟩ := null_all_traces hz T ht hp
  exact ⟨X.val,hs X hx,he⟩

theorem spread_support {μ : F → ℚ} (T : Q.powersetCard (d+1))
    (hn : spread Q d μ T ≠ 0) : T.val ∈ shadow (d+1) F := by
  by_contra h
  apply hn
  refine sum_eq_zero ?_
  intro A _
  exact if_neg fun ht => h (mem_shadow.mpr ⟨(mem_powersetCard.mp T.property).2,
    A.val,A.property,ht⟩)

end VCShadow
#print axioms VCShadow.null_active
#print axioms VCShadow.end_injective
