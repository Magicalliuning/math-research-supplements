import PointRemoval

/-!
# An actual finite family of tests for each cap, on Fin n

The ground set of every test family is exactly its support. In contrast
to a direct restriction of the conjecture, the reduction also applies
when the original ambient ground set includes arbitrary unused points.
-/
namespace VCShadow.Sections
open Finset

def AtCap (t : ℕ) : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), F.Nonempty → IsAC F → F.vcDim ≤ 3 →
    Large 3 F → HoleCap F t →
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F)

def Window (t : ℕ) : Prop :=
  ∀ n : Fin (limit3 t + 1), 9 ≤ n.val →
    ∀ F : Finset (Finset (Fin n.val)), usedPoints F = univ → HoleCap F t →
      7 ≤ (larger 3 F).card → ¬ SparseOverlap 3 F → MissingOne F (usedPoints F) →
      ¬ MissingAtMostOne F (usedPoints F) → ¬ Failure3 F

theorem Failure3.rejects {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (h : Failure3 F)
    (hc : F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F)) : False :=
  h.not_layer (hc.2.mp (le_antisymm hc.1 h.bad))

theorem Failure3.refutes_window {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {t : ℕ} (h : Failure3 F) (ht : HoleCap F t) :
    ¬ Window t := by
  intro hw
  have hle := h.limit ht
  obtain ⟨A,_,B,_,h1,h2,h3⟩ := counter_two_middle (Q := usedPoints F) (fun _ ha => in_used ha)
    (by decide) h.nonempty h.ac h.vc h.large h.bad h.not_layer
  obtain ⟨G,f,he,hg⟩ := full_representative F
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
  have hq : 9 ≤ (usedPoints F).card := by omega
  exact hw ⟨(usedPoints F).card,by omega⟩ hq G hg htG hk hc hm hn hG

theorem cap_iff_window (t : ℕ) : AtCap t ↔ Window t := by
  constructor
  · intro h n _ F _ ht _ _ _ _ hf
    exact hf.rejects (h n.val F hf.nonempty hf.ac hf.vc hf.large ht)
  · intro h n F hne hac hv hl ht
    by_cases hlt : F.card < (shadow 3 F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hL : Layer 3 F := by
      by_contra hn
      exact Failure3.refutes_window ⟨hne,hac,hv,hl,le_of_not_gt hlt,hn⟩ ht h
    exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

theorem dimension_three_iff_windows :
    (∀ n : ℕ, SolvesAt (Fin n) 3) ↔ ∀ t : ℕ, Window t := by
  constructor
  · intro h t
    exact (cap_iff_window t).mp (fun n F hne ha hv hl _ => h n F hne ha hv hl)
  · intro h n F hne ha hv hl
    apply (cap_iff_window n).mpr (h n) n F hne ha hv hl
    intro x _ y _ _
    exact (card_le_card (show missingLink F x y ⊆ univ from subset_univ _)).trans
      (by rw [card_univ,Fintype.card_fin])

end VCShadow.Sections
#print axioms VCShadow.Sections.Failure3.refutes_window
#print axioms VCShadow.Sections.cap_iff_window
#print axioms VCShadow.Sections.dimension_three_iff_windows
