import Mathlib

/-! Local checks for the two-half argument, not a proof of R2.H1. -/
namespace A402459.HalfRepeat

theorem halfRoots (Z x y b c s : ℚ) (hs : s ^ 2 = 1)
    (hx : x = Z * c + s * b) (hy : y = Z * b + s * c) :
    y ^ 2 - x ^ 2 = (Z ^ 2 - 1) * (b ^ 2 - c ^ 2) := by
  rw [hx, hy]
  linear_combination (c ^ 2 - b ^ 2) * hs

theorem lowPhase (Z A E D x C H s : ℤ) (hs : s ^ 2 = 1)
    (hx : D * x = Z * A + s * E) (hw : x ^ 2 = H * Z + C) :
    D ^ 2 * C - E ^ 2 =
      Z * (Z * A ^ 2 + 2 * s * A * E - D ^ 2 * H) := by
  linear_combination E ^ 2 * hs + (D * x + (Z * A + s * E)) * hx - D ^ 2 * hw

theorem threeClass (n : ℕ) :
    (3 : ZMod 8) ^ n = 1 ∨ (3 : ZMod 8) ^ n = 3 := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h|h <;> rw [h] <;> decide

theorem crossImpossible (i j : ℕ) (A E : ZMod 8)
    (ha : A ^ 2 = 1) (he : E ^ 2 = 1) :
    3 ^ i * A ^ 2 ≠ -(3 ^ j * E ^ 2) := by
  rw [ha, he, mul_one, mul_one]
  rcases threeClass i with h|h <;> rcases threeClass j with k|k <;>
    rw [h, k] <;> decide

theorem lastDigit (p : ℕ) (hp : 0 < p) (z m : ZMod 3)
    (hz : z = 1) (hm : m = (3 ^ p - 1) * z) : m = 2 := by
  have h : (3 : ZMod 3) = 0 := by decide
  rw [hm, hz, h, zero_pow (Nat.ne_of_gt hp)]
  decide

theorem sameFloor (y z : ℝ) (m : ℤ)
    (hl : 1 / 5 < z) (hr : z < 4 / 5)
    (h : |y - (m + z)| < 1 / 5) : ⌊y⌋ = m := by
  rw [abs_lt] at h
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

theorem gridZero (a m : ℤ) (q : ℕ) (hq : 0 < q)
    (h : |(a : ℝ) / q - m| < 1 / (q : ℝ)) :
    a = m * (q : ℤ) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  rw [abs_lt] at h
  obtain ⟨h₁, h₂⟩ := h
  have hl : (-1 : ℝ) < a - m * (q : ℝ) := by
    field_simp at h₁
    linarith
  have hr : (a : ℝ) - m * (q : ℝ) < 1 := by
    field_simp at h₂
    linarith
  have hl' : (-1 : ℤ) < a - m * (q : ℤ) := by exact_mod_cast hl
  have hr' : a - m * (q : ℤ) < (1 : ℤ) := by exact_mod_cast hr
  omega

#print axioms halfRoots
#print axioms lowPhase
#print axioms threeClass
#print axioms crossImpossible
#print axioms lastDigit
#print axioms sameFloor
#print axioms gridZero

end A402459.HalfRepeat
