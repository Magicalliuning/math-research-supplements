import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two cube exclusions for the signature (3, 5, 11)

The signed two-cubes theorem for n = 5 and n = 11 is a literature input
(Bennett, Bruni and Freitas, *Sums of two cubes as twisted perfect powers,
revisited*, Theorem 1.1).
This file formalizes the implication and the signs when moving a summand.
-/

namespace BealCubes3511

def SignedCubes (n : ℕ) : Prop := ∀ u v w : ℤ, u ≠ 0 → v ≠ 0 → w ≠ 0 →
  u.natAbs.Coprime v.natAbs → u ^ 3 + v ^ 3 ≠ w ^ n

theorem no_cube_bases (five : SignedCubes 5) (eleven : SignedCubes 11)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b)
    (eqn : a ^ 3 + b ^ 5 = c ^ 11) : (¬ ∃ t, b = t ^ 3) ∧ (¬ ∃ t, c = t ^ 3) := by
  have eqZ : (a : ℤ) ^ 3 + (b : ℤ) ^ 5 = (c : ℤ) ^ 11 := by exact_mod_cast eqn
  have hAC : a.Coprime c := by
    have h : (a ^ 3).Coprime (c ^ 11) := by
      rw [← eqn]
      exact Nat.coprime_self_add_right.mpr ((hab.pow_left 3).pow_right 5)
    exact (Nat.coprime_pow_right_iff (by decide : 0 < 11) a c).mp
      ((Nat.coprime_pow_left_iff (by decide : 0 < 3) a (c ^ 11)).mp h)
  constructor
  · rintro ⟨t, rfl⟩
    have ht : t ≠ 0 := by intro ht; simp [ht] at hb
    have hAt := (Nat.coprime_pow_right_iff (by decide : 0 < 3) a t).mp hab
    apply eleven (a : ℤ) ((t : ℤ) ^ 5) (c : ℤ) (by positivity) (by positivity) (by positivity)
    · simpa using hAt.pow_right 5
    · push_cast at eqZ
      simpa only [← pow_mul] using eqZ
  · rintro ⟨t, rfl⟩
    have ht : t ≠ 0 := by intro ht; simp [ht] at hc
    have hAt := (Nat.coprime_pow_right_iff (by decide : 0 < 3) a t).mp hAC
    apply five ((t : ℤ) ^ 11) (-(a : ℤ)) (b : ℤ) (by positivity) (by simp [ha.ne']) (by positivity)
    · simpa using (hAt.pow_right 11).symm
    · push_cast at eqZ
      calc
        ((t : ℤ) ^ 11) ^ 3 + (-(a : ℤ)) ^ 3 = ((t : ℤ) ^ 3) ^ 11 - (a : ℤ) ^ 3 := by ring
        _ = (b : ℤ) ^ 5 := by rw [← eqZ]; ring

end BealCubes3511
