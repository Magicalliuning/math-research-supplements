import PatternSum

/-!
# A count depending exponentially on cross-rank separation

There is no upper bound on member size, number of ranks or support.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {d m r : ℕ}

theorem distance_cost (hd : 1 ≤ d) (hm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : ∀ A ∈ F, m ≤ A.card)
    (hr : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → r ≤ (A \ B).card)
    (hc : (upper m F).card < 2^r + (2^r-1)*(m+1-r)) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine NoPattern.classify ?_ hd hne hac hv (fun A ha => hm.trans_le (hl A ha))
  exact fun _ _ h => hc.not_ge (h.exponential hl hr)

theorem distance_two_cost (hd : 1 ≤ d) (hm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : ∀ A ∈ F, m ≤ A.card)
    (hr : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → 2 ≤ (A \ B).card)
    (hc : (upper m F).card ≤ 3*m) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) :=
  distance_cost hd hm hne hac hv hl hr (by norm_num;omega)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.distance_cost
#print axioms VCShadow.FieldProof.distance_two_cost
