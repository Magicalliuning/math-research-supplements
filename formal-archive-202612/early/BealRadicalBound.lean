import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.FLT.Three

/-!
# An unconditional radical bound for Beal's equation

`rad n` is the product of the distinct prime divisors, as in the upstream
`ABC.radical`. All bounds use natural-number powers and exact comparisons.
-/

namespace BealRadicalBound

def rad (n : ℕ) : ℕ := n.primeFactors.prod id

private theorem rad_le_bases {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    rad (a ^ x * b ^ y * c ^ z) ≤ a * b * c := by
  have same : (a ^ x * b ^ y * c ^ z).primeFactors = (a * b * c).primeFactors := by
    simp only [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero x ha.ne') (pow_ne_zero y hb.ne'))
      (pow_ne_zero z hc.ne'), Nat.primeFactors_mul (pow_ne_zero x ha.ne') (pow_ne_zero y hb.ne'),
      Nat.primeFactors_mul (mul_ne_zero ha.ne' hb.ne') hc.ne', Nat.primeFactors_mul ha.ne' hb.ne',
      Nat.primeFactors_pow _ hx.ne', Nat.primeFactors_pow _ hy.ne', Nat.primeFactors_pow _ hz.ne']
  unfold rad
  rw [same]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hb) hc) (Nat.prod_primeFactors_dvd _)

private theorem three_bounds {a b c s i j k : ℕ} (hs : 0 < s)
    (h : a ^ 12 < s ^ i) (h' : b ^ 12 < s ^ j) (h'' : c ^ 12 ≤ s ^ k) :
    (a * b * c) ^ 12 < s ^ (i + j + k) := by
  rw [mul_pow, mul_pow, pow_add, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h h') h''
    (Nat.pow_pos_iff.mpr (Or.inl hs))

/-- The exponent-three theorem removes the only signature lacking the uniform gap. -/
theorem uniform {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z) (eqn : a ^ x + b ^ y = c ^ z) :
    rad (a ^ x * b ^ y * c ^ z) ^ 12 < (c ^ z) ^ 11 := by
  let s := c ^ z
  have hs : 0 < s := Nat.pow_pos_iff.mpr (Or.inl hc)
  have ax : a ^ x < s := by dsimp [s]; have : 0 < b ^ y := Nat.pow_pos_iff.mpr (Or.inl hb); omega
  have by' : b ^ y < s := by dsimp [s]; have : 0 < a ^ x := Nat.pow_pos_iff.mpr (Or.inl ha); omega
  have leftBound (u n k : ℕ) (hu : 0 < u) (hk : 0 < k) (hn : 12 ≤ n * k) (hs : u ^ n < s) :
      u ^ 12 < s ^ k := by
    calc
      _ ≤ u ^ (n * k) := Nat.pow_le_pow_right hu hn
      _ = (u ^ n) ^ k := pow_mul ..
      _ < s ^ k := Nat.pow_lt_pow_left hs hk.ne'
  have rightBound (k : ℕ) (hk : 12 ≤ z * k) : c ^ 12 ≤ s ^ k := by
    dsimp [s]; rw [← pow_mul]; exact Nat.pow_le_pow_right hc hk
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (rad_le_bases ha hb hc (by omega : 0 < x)
    (by omega : 0 < y) (by omega : 0 < z)) 12)
  by_cases hX : 4 ≤ x
  · exact three_bounds hs (leftBound a x 3 ha (by decide) (by omega) ax)
      (leftBound b y 4 hb (by decide) (by omega) by') (rightBound 4 (by omega))
  by_cases hY : 4 ≤ y
  · exact three_bounds hs (leftBound a x 4 ha (by decide) (by omega) ax)
      (leftBound b y 3 hb (by decide) (by omega) by') (rightBound 4 (by omega))
  by_cases hZ : 4 ≤ z
  · exact three_bounds hs (leftBound a x 4 ha (by decide) (by omega) ax)
      (leftBound b y 4 hb (by decide) (by omega) by') (rightBound 3 (by omega))
  obtain rfl : x = 3 := by omega
  obtain rfl : y = 3 := by omega
  obtain rfl : z = 3 := by omega
  exact (fermatLastTheoremThree a b c ha.ne' hb.ne' hc.ne' eqn).elim

/-- The sharper bound for the remaining mixed-odd signature. -/
theorem mixed {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (eqn : a ^ 3 + b ^ 5 = c ^ 11) : rad (a ^ 3 * b ^ 5 * c ^ 11) ^ 165 < (c ^ 11) ^ 103 := by
  let s := c ^ 11
  have hA : a ^ 3 < s := by dsimp [s]; have : 0 < b ^ 5 := Nat.pow_pos_iff.mpr (Or.inl hb); omega
  have hB : b ^ 5 < s := by dsimp [s]; have : 0 < a ^ 3 := Nat.pow_pos_iff.mpr (Or.inl ha); omega
  have hi : a ^ 165 < s ^ 55 := by simpa only [← pow_mul] using Nat.pow_lt_pow_left hA (by decide : 55 ≠ 0)
  have hj : b ^ 165 < s ^ 33 := by simpa only [← pow_mul] using Nat.pow_lt_pow_left hB (by decide : 33 ≠ 0)
  have hk : c ^ 165 = s ^ 15 := by dsimp [s]; rw [← pow_mul]
  calc
    _ ≤ (a * b * c) ^ 165 := Nat.pow_le_pow_left (rad_le_bases ha hb hc (by decide) (by decide) (by decide)) _
    _ < s ^ (55 + 33 + 15) := by
      rw [mul_pow, mul_pow, hk, pow_add, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hi hj) (Nat.pow_pos_iff.mpr (Or.inl (Nat.pow_pos_iff.mpr (Or.inl hc))))

end BealRadicalBound
