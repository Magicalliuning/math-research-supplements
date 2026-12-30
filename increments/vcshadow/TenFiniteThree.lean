import FiniteThree
import NineNoFailure

/-!
# Raising the dimension-three finite-window lower bound from nine to ten

Combining `FiniteThree` with `NineNoFailure.nine_no_failure`, any dimension-three
failure uses at least ten points, so every cap window `AtCap t` (and the full
dimension-three case of Zhao–Ge Conjecture 4.1) is equivalent to ruling out
failures on `10 ≤ n ≤ limit3 t`.
-/
namespace VCShadow.Sections
open Finset

theorem Failure3.support_ge_ten {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} (h : Failure3 F) : 10 ≤ (usedPoints F).card := by
  by_contra! hlt
  exact nine_no_failure h (Nat.lt_succ_iff.mp hlt)

def WindowTen (t : ℕ) : Prop :=
  ∀ n : Fin (limit3 t + 1), 10 ≤ n.val →
    ∀ F : Finset (Finset (Fin n.val)), usedPoints F = univ → HoleCap F t →
      7 ≤ (larger 3 F).card → ¬ SparseOverlap 3 F → MissingOne F (usedPoints F) →
      ¬ MissingAtMostOne F (usedPoints F) → ¬ Failure3 F

theorem Failure3.refutes_window_ten {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {t : ℕ} (h : Failure3 F) (ht : HoleCap F t) :
    ¬ WindowTen t := by
  intro hw
  have hle := h.limit ht
  obtain ⟨G, f, he, hg⟩ := full_representative F
  have hG : Failure3 G := relabel_fail (f := f) (by rw [he]; exact h)
  have htG : HoleCap G t := relabel_cap (f := f) (by rw [he]; exact ht)
  have hk : 7 ≤ (larger 3 G).card := by
    by_contra! hn
    exact hG.rejects (few_large_three_shadow (by decide) hG.nonempty hG.ac hG.vc hG.large
      (by omega))
  have hc : ¬ SparseOverlap 3 G := fun hh =>
    hG.rejects (overlap_cover_shadow (by decide) hG.nonempty hG.ac hG.vc hG.large hh)
  have hm := all_pairs_miss hG.nonempty hG.ac hG.vc hG.large hG.bad hG.not_layer
  have hn : ¬ MissingAtMostOne G (usedPoints G) := fun hh =>
    hG.rejects (linear_missing_shadow hG.nonempty hG.ac hG.vc hG.large hh)
  have hq : 10 ≤ (usedPoints F).card := h.support_ge_ten
  exact hw ⟨(usedPoints F).card, by omega⟩ hq G hg htG hk hc hm hn hG

theorem cap_iff_window_ten (t : ℕ) : AtCap t ↔ WindowTen t := by
  constructor
  · intro h n _ F _ ht _ _ _ _ hf
    exact hf.rejects (h n.val F hf.nonempty hf.ac hf.vc hf.large ht)
  · intro h n F hne hac hv hl ht
    by_cases hlt : F.card < (shadow 3 F).card
    · exact ⟨hlt.le, fun he => (hlt.ne he).elim, layer_eq_card⟩
    have hL : Layer 3 F := by
      by_contra hn
      exact Failure3.refutes_window_ten ⟨hne, hac, hv, hl, le_of_not_gt hlt, hn⟩ ht h
    exact ⟨(layer_eq_card hL).le, fun _ => hL, layer_eq_card⟩

theorem dimension_three_iff_windows_ten :
    (∀ n : ℕ, SolvesAt (Fin n) 3) ↔ ∀ t : ℕ, WindowTen t := by
  constructor
  · intro h t
    exact (cap_iff_window_ten t).mp (fun n F hne ha hv hl _ => h n F hne ha hv hl)
  · intro h n F hne ha hv hl
    apply (cap_iff_window_ten n).mpr (h n) n F hne ha hv hl
    intro x _ y _ _
    exact (card_le_card (show missingLink F x y ⊆ univ from subset_univ _)).trans
      (by rw [card_univ, Fintype.card_fin])

end VCShadow.Sections
#print axioms VCShadow.Sections.Failure3.support_ge_ten
#print axioms VCShadow.Sections.Failure3.refutes_window_ten
#print axioms VCShadow.Sections.cap_iff_window_ten
#print axioms VCShadow.Sections.dimension_three_iff_windows_ten
