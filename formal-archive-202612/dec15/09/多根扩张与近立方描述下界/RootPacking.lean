import Mathlib.Tactic

namespace Erdos564RootPacking
open Finset

/-- If every set of fewer than K root points can be avoided, then
    one can choose disjoint roots until their sizes can cover K. -/
theorem pack {X : Type*} [DecidableEq X] (good : Finset X → Prop)
    (u T : ℕ) (hu : 0 < u)
    (supply : ∀ A : Finset X, A.card < u*T →
      ∃ B : Finset X, good B ∧ B.card = u ∧ Disjoint B A) :
    ∀ t ≤ T, ∃ R : Finset (Finset X), R.card = t ∧
      (∀ B ∈ R, good B ∧ B.card = u) ∧
      (∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨∅, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨R,hr,hg,hd⟩ := ih (by omega)
    have hs : (R.biUnion id).card < u*T := by
      calc
        _ ≤ ∑ B ∈ R, (id B).card := card_biUnion_le
        _ ≤ ∑ _B ∈ R, u := sum_le_sum fun b hb => (hg b hb).2.le
        _ = u*t := by simp [hr, mul_comm]
        _ < u*T := Nat.mul_lt_mul_of_pos_left (by omega) hu
    obtain ⟨B,hb,he,ha⟩ := supply _ hs
    have ds : ∀ C ∈ R, Disjoint B C := by
      intro C hc
      exact ha.mono_right (fun x hx => mem_biUnion.mpr ⟨C,hc,hx⟩)
    have hn : B ∉ R := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
      exact disjoint_left.mp (ds B h) hx hx
    refine ⟨insert B R, by rw [card_insert_of_notMem hn, hr], ?_, ?_⟩
    · intro C hc
      rcases mem_insert.mp hc with rfl | h
      · exact ⟨hb,he⟩
      · exact hg _ h
    · intro C hc E he' hne
      rcases mem_insert.mp hc with rfl | hcR
      · exact ds E ((mem_insert.mp he').resolve_left (Ne.symm hne))
      rcases mem_insert.mp he' with rfl | heR
      · exact (ds _ hcR).symm
      · exact hd C hcR E heR hne

/-- Each root hit by a witness set pays at least one distinct witness point. -/
theorem count_hits {X : Type*} [DecidableEq X] (R : Finset (Finset X))
    (S : Finset X) (hd : ∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C)
    (hh : ∀ B ∈ R, ∃ x ∈ B, x ∈ S) :
    R.card ≤ S.card := by
  by_cases hR : R.Nonempty
  · obtain ⟨B,hB⟩ := hR
    obtain ⟨x,hx,_⟩ := hh B hB
    let _ : Nonempty X := ⟨x⟩
    choose! f h₁ h₂ using hh
    apply card_le_card_of_injOn f
    · intro B hb
      exact h₂ B hb
    · intro B hb C hc he
      by_contra hne
      exact disjoint_left.mp (hd B hb C hc hne)
        (h₁ B hb) (he.symm ▸ h₁ C hc)
  · simp [not_nonempty_iff_eq_empty.mp hR]

/-- Averaging an independent pair over a fresh uniform third coordinate. -/
theorem three_marginal {X : Type*} (S : Finset X) (w : X → ℝ)
    (f : X → X → X → ℝ) :
    (∑ z ∈ S, w z * ∑ x ∈ S, ∑ y ∈ S, w x * w y * f x y z) =
      ∑ z ∈ S, ∑ x ∈ S, ∑ y ∈ S, w x * w y * w z * f x y z := by
  simp only [mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

#print axioms pack
#print axioms count_hits
#print axioms three_marginal
end Erdos564RootPacking
