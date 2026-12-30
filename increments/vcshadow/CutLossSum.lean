import CutLoss

/-!
# A joint criterion with exact subtraction of private losses

The extra unit for a used point is added to its lost-face count when
strictness is certified. Without that certificate it can be counted
only if the point has no uncovered face.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {d : ℕ}

open Classical in
noncomputable def extras (d : ℕ) (F G : Finset (Finset α)) :=
  (usedPoints F).filter fun x =>
    uncovered d F x (G.memberSubfamily x) = ∅ ∨ StrictAt d F x (G.memberSubfamily x)

theorem correction_total (d : ℕ) (hg : G ⊆ F) :
    (∑ x ∈ usedPoints F, correction d F x (G.memberSubfamily x)) =
      (∑ T ∈ shadow d F, (lostAt F G T).card) + (extras d F G).card := by
  classical
  rw [← lost_sum d hg,extras,card_filter,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : StrictAt d F x (G.memberSubfamily x)
  · rw [correction_exact h,if_pos (Or.inr h)]
  rw [correction,if_neg h]
  rcases (uncovered d F x (G.memberSubfamily x)).eq_empty_or_nonempty with he | hn
  · rw [if_pos (Or.inl he),he,card_empty];decide
  rw [if_neg (not_or.mpr ⟨nonempty_iff_ne_empty.mp hn,h⟩)]
  have := card_pos.mpr hn
  omega

theorem correction_floor (d : ℕ) (hg : G ⊆ F) :
    (usedPoints F).card ≤ (∑ T ∈ shadow d F, (lostAt F G T).card) + (extras d F G).card := by
  rw [← correction_total d hg]
  simpa using (sum_le_sum (s := usedPoints F)
    (fun x _ => correction_pos d F x (G.memberSubfamily x)))

theorem Least.corrected_arrivals [Fintype α] (h : Least d F) (hg : G ⊆ F) :
    (shadow d F).card*d + (∑ T ∈ shadow d F, (lostAt F G T).card) + (extras d F G).card ≤
      cost (F \ G) + (∑ B ∈ F, (arrivals G B).card) := by
  rw [add_assoc,← correction_total d hg,← combined_cost hg]
  exact h.corrected_sum (fun x => G.memberSubfamily x) (fun x _ => link_sub hg x)

def CorrectedTest : Prop :=
  ∀ n d : ℕ, 3 ≤ d → ∀ F : Finset (Finset (Fin n)), IsAC F → F.vcDim ≤ d →
    Large d F → Tight d F →
    ∃ G ⊆ F, cost (F \ G) + (∑ B ∈ F, (arrivals G B).card) <
      (shadow d F).card*d + (∑ T ∈ shadow d F, (lostAt F G T).card) + (extras d F G).card

theorem joint_sufficient (h : JointTest) : CorrectedTest := by
  intro n d hd F ha hv hl ht
  obtain ⟨G,hg,hh⟩ := h n d hd F ha hv hl ht
  exact ⟨G,hg,hh.trans_le (by have := correction_floor d hg;omega)⟩

theorem solve_corrected (h : CorrectedTest) (n d : ℕ) (hd : 1 ≤ d) : SolvesAt (Fin n) d := by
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
      exact hv'.not_ge (hH.corrected_arrivals hV)
    exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

theorem conjecture_iff_corrected : Conjecture ↔ CorrectedTest :=
  ⟨fun h => joint_sufficient (conjecture_iff_joint.mp h),fun h n d hd => solve_corrected h n d hd⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.Least.corrected_arrivals
#print axioms VCShadow.Descent.conjecture_iff_corrected
