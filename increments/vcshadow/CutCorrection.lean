import CutAccount

/-!
# Counting lost projected faces without double use of strictness

There is always one unit of slack at the point. When the kept
antichain includes a member above d, the loss of each projected face
and the strict unit are additive unless all positive tails were kept
and the kept antichain is a full layer.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F S : Finset (Finset α)}
    {x : α} {d : ℕ}

def StrictAt (d : ℕ) (F : Finset (Finset α)) (x : α) (S : Finset (Finset α)) : Prop :=
  (∃ A ∈ kept F x S, d < A.card) ∧ ¬ (S = F.memberSubfamily x ∧ Layer d (kept F x S))

open Classical in
noncomputable def correction (d : ℕ) (F : Finset (Finset α)) (x : α)
    (S : Finset (Finset α)) :=
  max 1 ((uncovered d F x S).card + if StrictAt d F x S then 1 else 0)

theorem correction_pos (d : ℕ) (F : Finset (Finset α)) (x : α) (S : Finset (Finset α)) :
    1 ≤ correction d F x S := le_max_left _ _

theorem correction_lost (d : ℕ) (F : Finset (Finset α)) (x : α) (S : Finset (Finset α)) :
    (uncovered d F x S).card ≤ correction d F x S :=
  le_trans (Nat.le_add_right _ _) (le_max_right _ _)

theorem correction_exact (h : StrictAt d F x S) :
    correction d F x S = (uncovered d F x S).card + 1 := by
  classical
  rw [correction,if_pos h,max_eq_right (by omega)]

variable [Fintype α]

theorem Least.selected_strict (h : Least d F) (hx : x ∈ usedPoints F)
    (hs : S ⊆ F.memberSubfamily x) (hp : StrictAt d F x S) :
    (kept F x S).card < (shadow d (kept F x S)).card := by
  by_contra! hge
  obtain ⟨⟨A,ha,hh⟩,hn⟩ := hp
  rcases h.selected_extremal hx (kept_sub hs) (kept_ac h.ac hs) hge with he | ⟨hL,hall⟩
  · exact hh.ne (he _ ha).symm
  exact hn ⟨kept_full h.ac hs hall,hL⟩

theorem Least.corrected_point (h : Least d F) (hx : x ∈ usedPoints F)
    (hs : S ⊆ F.memberSubfamily x) :
    budget d F x + correction d F x S ≤ costAt F x S := by
  classical
  have he := cut_identity_faces h.tight h.ac hs
  have hw := h.local_cost hx hs
  have hc := h.selected_count hx (kept_sub hs) (kept_ac h.ac hs)
  by_cases hh : StrictAt d F x S
  · rw [correction_exact hh]
    have := h.selected_strict hx hs hh
    omega
  rw [correction,if_neg hh]
  omega

theorem Least.corrected_sum (h : Least d F) (s : α → Finset (Finset α))
    (hs : ∀ x ∈ usedPoints F, s x ⊆ F.memberSubfamily x) :
    (shadow d F).card*d + (∑ x ∈ usedPoints F, correction d F x (s x)) ≤
      ∑ x ∈ usedPoints F, costAt F x (s x) := by
  have hh := sum_le_sum (fun x hx => h.corrected_point hx (hs x hx))
  rwa [sum_add_distrib,budget_sum] at hh

end VCShadow.Descent
#print axioms VCShadow.Descent.Least.corrected_point
#print axioms VCShadow.Descent.Least.corrected_sum
