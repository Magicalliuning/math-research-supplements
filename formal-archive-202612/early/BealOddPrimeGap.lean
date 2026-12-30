import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BealOddPrimeGap

/-- Bernoulli's inequality at exponent `t / 4` bounds four equal factors. -/
private theorem fourth_lower {x : ℝ} {p t : ℕ} (hx : 1 ≤ x) (ht : 4 ≤ t)
    (gap : (p : ℝ) - 1 ≤ (x - 1) * t) :
    (((p : ℝ) + 3) / 4) ^ 4 ≤ x ^ t := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have bern := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x - 1 by linarith) (show 1 ≤ (t : ℝ) / 4 by linarith)
  rw [show 1 + (x - 1) = x by ring] at bern
  have base : ((p : ℝ) + 3) / 4 ≤ x ^ ((t : ℝ) / 4) :=
    le_trans (by linarith only [gap]) bern
  calc
    _ ≤ (x ^ ((t : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) base 4
    _ = x ^ t := by
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ x), Nat.cast_ofNat,
        div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]

/-- The fourth-power lower bound, raised to `p`, strictly exceeds the ramified coefficient. -/
private theorem coefficient_lt {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (2 : ℝ) ^ (p - 1) * (p : ℝ) ^ p < ((((p : ℝ) + 3) / 4) ^ 4) ^ p := by
  by_cases h3 : p = 3
  · subst p
    norm_num
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    omega
  let w := ((p : ℝ) + 3) / 4
  have hw : 2 ≤ w := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5
    dsimp [w]
    linarith
  have cube : (2 : ℝ) ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (by norm_num) hw 3
  have base : 2 * (p : ℝ) ≤ w ^ 4 := calc
    _ ≤ 8 * w := by dsimp [w]; linarith
    _ ≤ w ^ 4 := by
      rw [pow_succ w 3]
      exact mul_le_mul_of_nonneg_right (by norm_num at cube; exact cube) (by linarith)
  calc
    _ < (2 : ℝ) ^ p * (p : ℝ) ^ p := by
      apply mul_lt_mul_of_pos_right _ (pow_pos (by exact_mod_cast hp.pos) _)
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    _ = (2 * (p : ℝ)) ^ p := (mul_pow ..).symm
    _ ≤ (w ^ 4) ^ p := pow_le_pow_left₀ (by positivity) base p

/-- In the ramified branch the factor gap gives the strict bound `n < s * t`. -/
theorem ramified {p s t a n : ℕ} (hp : p.Prime) (ho : Odd p) (ps : p ≤ s)
    (large : 2 * p < t) (gap : t + (p - 1) ≤ a)
    (near : a ^ n ≤ (2 ^ (p - 1) * p ^ p) * t ^ n) : n < s * t := by
  have ht : 4 ≤ t := by have := hp.two_le; omega
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  let x := (a : ℝ) / t
  have prod : x * t = a := div_mul_cancel₀ _ htpos.ne'
  have hx : 1 ≤ x := by
    apply (le_div_iff₀ htpos).mpr
    simpa only [one_mul] using (show (t : ℝ) ≤ a by exact_mod_cast (show t ≤ a by omega))
  have gap' : (p : ℝ) - 1 ≤ (x - 1) * t := by
    have bound : (t : ℝ) + p ≤ a + 1 := by
      exact_mod_cast (show t + p ≤ a + 1 by omega)
    linarith only [bound, prod]
  have strict := (coefficient_lt hp ho).trans_le
    (pow_le_pow_left₀ (by positivity) (fourth_lower hx ht gap') p)
  have upper : x ^ n ≤ (2 : ℝ) ^ (p - 1) * (p : ℝ) ^ p := by
    dsimp [x]
    rw [div_pow, div_le_iff₀ (pow_pos htpos n)]
    exact_mod_cast near
  by_contra! bad
  have len : t * p ≤ n := (Nat.mul_comm p t ▸ Nat.mul_le_mul_right t ps).trans bad
  rw [← pow_mul] at strict
  exact (not_lt_of_ge upper) (strict.trans_le (pow_le_pow_right₀ hx len))

end BealOddPrimeGap
