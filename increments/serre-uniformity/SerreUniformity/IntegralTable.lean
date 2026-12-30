import SerreUniformity.CMIntervals
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Cubic remainders at the cusp

A geometric majorant after the first three terms handles both series.
For the Euler product there is no need to determine the next nonzero
coefficient. The cubic bound suffices for rounding the quotient.
-/

open UpperHalfPlane ModularForm Real Finset
open Function.Periodic (qParam)
open scoped ArithmeticFunction.sigma

namespace SerreUniformity

private theorem tail_three {a : ℕ → ℂ} {x v : ℂ} {C R : ℝ}
    (hs : HasSum (fun n : ℕ => a n * x ^ n) v)
    (_hc : 0 ≤ C) (hr : 0 ≤ R) (h : R * ‖x‖ < 1)
    (bound : ∀ k : ℕ, ‖a (k + 3)‖ ≤ C * R ^ k) :
    ‖v - (a 0 + a 1 * x + a 2 * x ^ 2)‖ ≤ C * ‖x‖ ^ 3 * (1 - R * ‖x‖)⁻¹ := by
  have tail : HasSum (fun k : ℕ => a (k + 3) * x ^ (k + 3))
      (v - (a 0 + a 1 * x + a 2 * x ^ 2)) := by
    simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one] using
      (hasSum_nat_add_iff' 3).2 hs
  have major := (hasSum_geometric_of_lt_one (mul_nonneg hr (norm_nonneg x)) h).mul_left
    (C * ‖x‖ ^ 3)
  refine tail.norm_le_of_bounded major fun k => ?_
  rw [norm_mul, norm_pow, pow_add]
  calc
    _ ≤ C * R ^ k * (‖x‖ ^ k * ‖x‖ ^ 3) :=
      mul_le_mul_of_nonneg_right (bound k) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem fourth_geometric (k : ℕ) : (k + 3) ^ 4 ≤ 81 * 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have step : (k + 4) ^ 4 ≤ 4 * (k + 3) ^ 4 := by
      have e : 4 * (k + 3) ^ 4 =
          (k + 4) ^ 4 + (3 * k ^ 4 + 32 * k ^ 3 + 120 * k ^ 2 + 176 * k + 68) := by ring
      rw [e]
      exact Nat.le_add_right _ _
    calc
      (k + 1 + 3) ^ 4 = (k + 4) ^ 4 := rfl
      _ ≤ 4 * (k + 3) ^ 4 := step
      _ ≤ 4 * (81 * 4 ^ k) := Nat.mul_le_mul_left 4 ih
      _ = _ := by ring

-- The coefficient formula follows directly from Mathlib, as in the level-one
-- expansion in Sernau's abc-lean, Lib/Modular/Expansions/LevelOne.lean.
private theorem coeff_four (n : ℕ) :
    (qExpansion 1 E₄).coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
  have hb : bernoulli 4 = -1 / 30 := by decide +kernel
  norm_num [E₄, EisensteinSeries.E_qExpansion_coeff _ (show Even 4 by decide), hb]

theorem eisenstein_cubic {τ : ℍ} {q : ℂ} (hq : qParam 1 τ = q) (hr : ‖q‖ ≤ 1 / 4000) :
    ‖E₄ τ - (1 + 240 * q + 2160 * q ^ 2)‖ ≤ 20000 * ‖q‖ ^ 3 := by
  have hs := ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL τ
  rw [hq] at hs
  have h4 : 4 * ‖q‖ < 1 := by linarith
  have hb (k : ℕ) : ‖(qExpansion 1 E₄).coeff (k + 3)‖ ≤ 19440 * (4 : ℝ) ^ k := by
    rw [coeff_four, ite_eq_right (by omega), norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have hσ : (σ 3 (k + 3) : ℝ) ≤ 81 * 4 ^ k := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 3 (k + 3)).trans (fourth_geometric k)
    linarith
  have t := tail_three hs (by norm_num : (0 : ℝ) ≤ 19440) (by norm_num : (0 : ℝ) ≤ 4) h4 hb
  have h1 : σ 3 1 = 1 := by decide
  have h2 : σ 3 2 = 9 := by decide
  have hh : (qExpansion 1 E₄).coeff 0 + (qExpansion 1 E₄).coeff 1 * q +
      (qExpansion 1 E₄).coeff 2 * q ^ 2 = 1 + 240 * q + 2160 * q ^ 2 := by
    norm_num [coeff_four, h1, h2]
  rw [hh] at t
  refine t.trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hr (pow_nonneg (norm_nonneg q) 3),
    pow_nonneg (norm_nonneg q) 3]

private theorem euler_coeff_bound (n : ℕ) : ‖(PowerSeries.pentagonalSeries ℂ).coeff n‖ ≤ 1 := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    simp
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ h]

theorem euler_cubic {q : ℂ} (hr : ‖q‖ ≤ 1 / 4000) :
    ‖eulerFunction q - (1 - q - q ^ 2)‖ ≤ 2 * ‖q‖ ^ 3 := by
  have hs := hasSum_eulerFunction_pentagonalSeries (show ‖q‖ < 1 by linarith)
  have hb (k : ℕ) : ‖(PowerSeries.pentagonalSeries ℂ).coeff (k + 3)‖ ≤ 1 * (1 : ℝ) ^ k := by
    simpa using euler_coeff_bound (k + 3)
  have t := tail_three hs zero_le_one zero_le_one (by linarith) hb
  have h0 : (PowerSeries.pentagonalSeries ℂ).coeff 0 = 1 := by
    simpa [show pentagonal 0 = 0 by decide] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ 0
  have h1 : (PowerSeries.pentagonalSeries ℂ).coeff 1 = -1 := by
    simpa [show pentagonal 1 = 1 by decide] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ 1
  have h2 : (PowerSeries.pentagonalSeries ℂ).coeff 2 = -1 := by
    simpa [show pentagonal (-1) = 2 by decide] using PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (-1)
  rw [h0, h1, h2, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
    one_mul, one_mul] at t
  refine t.trans ?_
  have h : (1 - ‖q‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

#print axioms eisenstein_cubic
#print axioms euler_cubic

end SerreUniformity

/-!
# A truncation estimate for the quotient defining the modular invariant

The bound applies on a complex punctured disk. Only the final rounding
argument uses a real value of q.
-/
open UpperHalfPlane ModularForm
open Function.Periodic (qParam)
namespace SerreUniformity

private theorem perturb_power {x y : ℂ} (hx : ‖x‖ ≤ 1.1) (hy : ‖y‖ ≤ 1.1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ * n * 1.1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = (x - y) * x ^ n + y * (x ^ n - y ^ n) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ ‖x - y‖ * 1.1 ^ n + 1.1 * (‖x - y‖ * n * 1.1 ^ n) := by gcongr
      _ ≤ _ := by
        rw [Nat.cast_succ, pow_succ]
        linarith only [show 0 ≤ ‖x - y‖ * (1.1 : ℝ) ^ n by positivity]

private theorem quotient_bound {q x y a b : ℂ} (h0 : 0 < ‖q‖) (hr : ‖q‖ ≤ 1 / 4000)
    (hx : ‖x - a‖ ≤ 20000 * ‖q‖ ^ 3) (hy : ‖y - b‖ ≤ 2 * ‖q‖ ^ 3)
    (ha : ‖a‖ ≤ 1.09) (hb : |‖b‖ - 1| ≤ 0.005) :
    ‖x ^ 3 / (q * y ^ 24) - a ^ 3 / (q * b ^ 24)‖ ≤ 1 / 10 := by
  have ht := pow_le_pow_left₀ h0.le hr 3
  have hx' : ‖x‖ ≤ 1.1 := by linarith [norm_sub_norm_le x a]
  have hb' := abs_le.mp hb
  have hy' := abs_le.mp ((abs_norm_sub_norm_le y b).trans hy)
  have hy0 : 0.99 ≤ ‖y‖ := by linarith
  have hb0 : 0.99 ≤ ‖b‖ := by linarith
  have hx3 : ‖x ^ 3 - a ^ 3‖ ≤ 80000 * ‖q‖ ^ 3 := by
    refine (perturb_power hx' (by linarith : ‖a‖ ≤ 1.1) 3).trans ?_
    norm_num
    linarith only [hx, norm_nonneg (x - a)]
  have hy24 : ‖y ^ 24 - b ^ 24‖ ≤ 500 * ‖q‖ ^ 3 := by
    refine (perturb_power (by linarith : ‖y‖ ≤ 1.1) (by linarith : ‖b‖ ≤ 1.1) 24).trans ?_
    norm_num
    linarith only [hy, norm_nonneg (y - b)]
  have ha3 : ‖a ^ 3‖ ≤ 2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 3).trans (by norm_num)
  have hb24 : ‖b ^ 24‖ ≤ 2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖b‖ ≤ 1.01) 24).trans (by norm_num)
  have den : 0.5 * ‖q‖ ≤ ‖q * y ^ 24 * b ^ 24‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ ‖q‖ * 0.99 ^ 24 * 0.99 ^ 24 := by linarith only [h0]
      _ ≤ _ := by gcongr
  have num :
      ‖(x ^ 3 - a ^ 3) * b ^ 24 - a ^ 3 * (y ^ 24 - b ^ 24)‖ ≤ 161000 * ‖q‖ ^ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul]
    calc
      _ ≤ 80000 * ‖q‖ ^ 3 * 2 + 2 * (500 * ‖q‖ ^ 3) := by gcongr
      _ = _ := by ring
  have hq : q ≠ 0 := norm_pos_iff.mp h0
  have hyy : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hbb : b ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show x ^ 3 / (q * y ^ 24) - a ^ 3 / (q * b ^ 24) =
        ((x ^ 3 - a ^ 3) * b ^ 24 - a ^ 3 * (y ^ 24 - b ^ 24)) /
          (q * y ^ 24 * b ^ 24) by field_simp; ring, norm_div]
  refine (div_le_div₀ (by positivity) num (by positivity) den).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h2 := pow_le_pow_left₀ h0.le hr 2
  linarith only [h0, mul_le_mul_of_nonneg_left h2 h0.le]

theorem cubic_truncation {τ : ℍ} {q : ℂ} (hq : qParam 1 τ = q)
    (h0 : q ≠ 0) (hr : ‖q‖ ≤ 1 / 4000) :
    ‖E₄ τ ^ 3 / (q * eulerFunction q ^ 24) -
      (1 + 240 * q + 2160 * q ^ 2) ^ 3 / (q * (1 - q - q ^ 2) ^ 24)‖ ≤ 1 / 10 := by
  apply quotient_bound (norm_pos_iff.mpr h0) hr (eisenstein_cubic hq hr) (euler_cubic hr)
  · apply (norm_add_le _ _).trans
    have t := norm_add_le (1 : ℂ) (240 * q)
    rw [norm_one, norm_mul, Complex.norm_ofNat] at t
    rw [norm_mul, Complex.norm_ofNat, norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg q) hr 2]
  · rw [← norm_one (α := ℂ)]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [show (1 - q - q ^ 2) - 1 = -(q + q ^ 2) by ring, norm_neg]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg q) hr 2]

#print axioms cubic_truncation
end SerreUniformity

/-!
# Rounding an integral modular invariant at the eleven real parameters

The conclusion uses an integer as input, with no class number assumption.
The argument neither assumes nor supplies integrality of arbitrary singular moduli.
-/

open Real UpperHalfPlane ModularForm
open Function.Periodic (qParam)
namespace SerreUniformity

/-- The Euler product formula, directly from Mathlib's product for Δ.
See also Sernau, Lib/Modular/Expansions/LevelOne.lean. -/
private theorem prod_delta (τ : ℍ) :
    discriminant τ = qParam 1 τ * eulerFunction (qParam 1 τ) ^ 24 := by
  have prod := ((hasProd_eulerFunction (norm_qParam_lt_one 1 τ)).pow 24).tprod_eq
  rw [discriminant_eq_q_prod]
  exact congrArg (fun w : ℂ => qParam 1 τ * w) prod

theorem integer_of_cert {d Jabs sqLo sqHi : ℕ} {isEven : Bool} (hd : 0 < d)
    (hcert : checkCMCert d isEven Jabs sqLo sqHi = true)
    {τ : ℍ} (hq : qParam 1 τ =
      (((if isEven then (1 : ℝ) else -1) * Real.exp (-(π * √(d : ℝ))) : ℝ) : ℂ))
    {m : ℤ} (hm : E₄ τ ^ 3 / discriminant τ = (m : ℂ)) :
    m = if isEven then (Jabs : ℤ) else -(Jabs : ℤ) := by
  let r := (if isEven then (1 : ℝ) else -1) * Real.exp (-(π * √(d : ℝ)))
  let J := if isEven then (Jabs : ℤ) else -(Jabs : ℤ)
  let f : ℝ := (1 + 240 * r + 2160 * r ^ 2) ^ 3 / (r * (1 - r - r ^ 2) ^ 24)
  have cert : 0 < |r| ∧ |r| ≤ 1 / 4000 ∧ |f - (J : ℝ)| ≤ 4 / 10 :=
    cmRatApprox_close_of_cert hd isEven Jabs sqLo sqHi hcert
  change qParam 1 τ = (r : ℂ) at hq
  have h0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp cert.1)
  have err := cubic_truncation hq h0 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact cert.2.1)
  rw [prod_delta, hq] at hm
  rw [hm] at err
  have hreal : |(m : ℝ) - f| ≤ 1 / 10 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    dsimp [f]
    push_cast
    exact err
  have hlt : |(m : ℝ) - (J : ℝ)| < 1 := by
    linarith only [abs_sub_le (m : ℝ) f (J : ℝ), hreal, cert.2.2]
  have hZ : |m - J| < 1 := by exact_mod_cast hlt
  change m = J
  have hz := abs_lt.mp hZ
  omega

/-- Real q-parameter, including the minus sign for odd d. -/
noncomputable def signedQ (d : ℕ) : ℂ :=
  (((if d % 2 = 0 then (1 : ℝ) else -1) * Real.exp (-(π * √(d : ℝ))) : ℝ) : ℂ)

set_option maxHeartbeats 800000 in
theorem integer_value_table {τ : ℍ} {d : ℕ}
    (hd : d ∈ ([7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163] : List ℕ))
    (hq : qParam 1 τ = signedQ d) {m : ℤ} (hm : E₄ τ ^ 3 / discriminant τ = (m : ℂ)) :
    m ∈ ([-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000] : List ℤ) := by
  have t := checkCMCert_all11
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [integer_of_cert (by decide) t.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.2.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.2.2.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.2.2.2.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.2.2.2.2.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.2.2.2.2.2.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.2.2.2.2.2.2.2.1 hq hm]
    decide
  · rw [integer_of_cert (by decide) t.2.2.2.2.2.2.2.2.2.2 hq hm]
    decide

#print axioms integer_value_table
end SerreUniformity
