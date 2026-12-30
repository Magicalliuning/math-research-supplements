import ClassSum

/-!
# A single numerical test without choosing a point or a matching

The test is on tight families. In each row B count the distinct
singleton traces of the selected rows outside B. Omitting a row
from the selection costs its cardinality. The permitted total
includes one less than the number of used points as slack.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d : ℕ}

theorem layer_arrivals (h : Layer d F) :
    (∑ B ∈ F, (arrivals F B).card) ≤ F.card*d := by
  obtain ⟨r,Q,hr,hq,rfl⟩ := h
  have hs (B : Finset α) (hb : B ∈ Q.powersetCard r) :
      (arrivals (Q.powersetCard r) B).card ≤ d := by
    have hsub : arrivals (Q.powersetCard r) B ⊆ Q \ B := by
      intro x hx
      obtain ⟨A,ha,he⟩ := in_arrivals.mp hx
      exact sdiff_subset_sdiff_left B (mem_powersetCard.mp ha).1
        (he.symm.subset (mem_singleton_self _))
    obtain ⟨hbq,hbc⟩ := mem_powersetCard.mp hb
    exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset hbq,hbc,hq];omega)
  simpa using sum_le_sum hs

def JointTest : Prop :=
  ∀ n d : ℕ, 3 ≤ d → ∀ F : Finset (Finset (Fin n)), IsAC F → F.vcDim ≤ d →
    Large d F → Tight d F →
    ∃ G ⊆ F, cost (F \ G) + (∑ B ∈ F, (arrivals G B).card) <
      (shadow d F).card*d + (usedPoints F).card

theorem solve_joint (h : JointTest) (n d : ℕ) (hd : 1 ≤ d) : SolvesAt (Fin n) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hn ha hv hl
    by_cases hlt : G.card < (shadow d G).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hL : Layer d G := by
      by_contra hno
      obtain ⟨K,_,hk⟩ := residual_below hd hn ha hv hl (le_of_not_gt hlt) hno
      obtain ⟨H,hH⟩ := least_at_dimension hk (fun j hj hlt' => ih j hlt' hj)
      obtain ⟨V,hV,hv'⟩ := h n d hk.three_le H hH.ac hH.vc hH.large hH.tight
      exact hv'.not_ge (hH.arrivals_bound hV)
    exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

theorem conjecture_iff_joint : Conjecture ↔ JointTest := by
  constructor
  · intro h n d hd G ha hv hl ht
    have hL := (h n d (by omega) G ht.nonempty ha hv hl).2.mp ht.equal
    have hh := layer_arrivals hL
    rw [ht.equal] at hh
    obtain ⟨i,hi,_⟩ := layer_anchor (by omega) hL
    have := card_pos.mpr (show (usedPoints G).Nonempty from ⟨i,hi⟩)
    refine ⟨G,Subset.rfl,?_⟩
    rw [show cost (G \ G) = 0 by simp [cost]]
    omega
  exact fun h n d hd => solve_joint h n d hd

end VCShadow.Descent
#print axioms VCShadow.Descent.layer_arrivals
#print axioms VCShadow.Descent.conjecture_iff_joint
