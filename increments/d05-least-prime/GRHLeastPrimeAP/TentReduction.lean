/-
Copyright 2026 Magicalliuning.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.NormNum.RealSqrt
public import GRHLeastPrimeAP.Defs
public import GRHLeastPrimeAP.PrimitiveTransfer

/-!
# The three-scale weight and the remaining analytic estimate

The weight in the original statement is exactly the positive part of
the lower envelope of two affine functions of √(n/m).
-/

@[expose] public section

open ArithmeticFunction DirichletCharacter Finset
open scoped Classical

namespace GRHLeastPrimeAP

theorem tentWeight_shape {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    tentWeight m n =
      max 0 (min (Real.sqrt ((n : ℝ) / m) - 1) (2 - Real.sqrt ((n : ℝ) / m) / 2)) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let r := Real.sqrt ((n : ℝ) / m)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r ^ 2 = (n : ℝ) / m := Real.sq_sqrt (by positivity)
  have hcut (k : ℕ) : n < k * m ↔ r ^ 2 < k := by
    rw [hs, div_lt_iff₀ hm0]
    norm_cast
  have hs16 : Real.sqrt ((n : ℝ) / (16 * m : ℕ)) = r / 4 := by
    unfold r
    rw [Nat.cast_mul, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity)]
    norm_num
    ring
  have hs4 : Real.sqrt ((n : ℝ) / (4 * m : ℕ)) = r / 2 := by
    unfold r
    rw [Nat.cast_mul, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity)]
    norm_num
    ring
  have hcut1 : n < m ↔ r ^ 2 < 1 := by simpa using hcut 1
  have hr : Real.sqrt ((n : ℝ) / m) = r := rfl
  unfold tentWeight
  simp only [← Real.sqrt_eq_rpow, hs16, hs4, hr, hcut 16, hcut 4, hcut1, Nat.cast_ofNat]
  rcases lt_or_ge r 1 with h | h
  · rw [if_pos (by nlinarith : r ^ 2 < 16), if_pos (by nlinarith : r ^ 2 < 4),
      if_pos (by nlinarith : r ^ 2 < 1), min_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  rcases lt_or_ge r 2 with h' | h'
  · rw [if_pos (by nlinarith : r ^ 2 < 16), if_pos (by nlinarith : r ^ 2 < 4),
      if_neg (by nlinarith : ¬ r ^ 2 < 1), min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  rcases lt_or_ge r 4 with h'' | h''
  · rw [if_pos (by nlinarith : r ^ 2 < 16), if_neg (by nlinarith : ¬ r ^ 2 < 4),
      if_neg (by nlinarith : ¬ r ^ 2 < 1), min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [if_neg (by nlinarith : ¬ r ^ 2 < 16), if_neg (by nlinarith : ¬ r ^ 2 < 4),
      if_neg (by nlinarith : ¬ r ^ 2 < 1), min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem tentWeight_eq_zero_of_le {m n : ℕ} (hm : 1 ≤ m) (h : n ≤ m) :
    tentWeight m n = 0 := by
  rw [tentWeight_shape hm]
  refine max_eq_left (le_trans (min_le_left _ _) (sub_nonpos.mpr ?_))
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [Real.sqrt_le_iff]
  exact ⟨zero_le_one, by rw [one_pow, div_le_iff₀ hm0, one_mul]; exact_mod_cast h⟩

theorem tentWeight_eq_zero_of_ge {m n : ℕ} (h : 16 * m ≤ n) :
    tentWeight m n = 0 := by
  simp [tentWeight, show ¬ n < 16 * m by omega, show ¬ n < 4 * m by omega,
        show ¬ n < m by omega]

theorem tentWeight_nonneg {m n : ℕ} (hm : 1 ≤ m) : 0 ≤ tentWeight m n := by
  rw [tentWeight_shape hm]
  exact le_max_left _ _

theorem tentWeight_le_one {m n : ℕ} (hm : 1 ≤ m) : tentWeight m n ≤ 1 := by
  rw [tentWeight_shape hm]
  refine max_le zero_le_one ?_
  rcases le_total (Real.sqrt ((n : ℝ) / m)) 2 with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem tentWeight_peak {m : ℕ} (hm : 1 ≤ m) : tentWeight m (4 * m) = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [tentWeight_shape hm, Nat.cast_mul, mul_div_cancel_right₀ _ hm0]
  norm_num

/-- The exact primitive character bound needed to complete the argument.
The statement includes the unique primitive principal character at level one. -/
def PrimitiveTentEstimate : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    ∀ m : ℕ, 1 ≤ m →
      ‖(∑ n ∈ Ioo 0 (16 * m), χ n * (Λ n : ℂ) * (tentWeight m n : ℂ)) -
         (if χ = 1 then 7 * (m : ℂ) else 0)‖ ≤
         (24 * Real.log d + 144) * Real.sqrt m + 27

theorem exists_prime_modEq_of_tent_estimate (he : PrimitiveTentEstimate)
    (q a : ℕ) (hq : 2 ≤ q) (ha : a.Coprime q) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ q.totient + 1 < p ∧
      (p : ℝ) < 57648 * ((q.totient : ℝ) * Real.log q) ^ 2 :=
  exists_prime_modEq_of_primitive_estimate tentWeight
    (fun _ hm _ hn => tentWeight_eq_zero_of_le hm hn)
    (fun _ hm _ _ => by rw [abs_of_nonneg (tentWeight_nonneg hm)]; exact tentWeight_le_one hm)
    he q a hq ha

end GRHLeastPrimeAP

#print axioms GRHLeastPrimeAP.tentWeight_shape
#print axioms GRHLeastPrimeAP.tentWeight_peak
#print axioms GRHLeastPrimeAP.exists_prime_modEq_of_tent_estimate
