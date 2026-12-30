/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import GRHLeastPrimeAP.Defs
import GRHLeastPrimeAP.DirichletHadamard
import SchoenfeldRH.Lemmas.p4.DigammaAux

/-!
# Zero-Sum Bound for Primitive Dirichlet L-Functions under GRH (Zero-Counting Free)

By subtracting the Hadamard partial-fraction expansion of `logDeriv (completedLFunction χ)` at
`s = 2` and `s = -1 = 1 - 2`, the unknown constant `logDeriv (completedLFunction χ) 0` cancels
identically. Using the functional equation `completedLFunction_one_sub` and bounding both logarithmic derivatives
at `s = 2`, we obtain:

  `∑' ρ, m_ρ * (3 / (9/4 + (Im ρ)^2)) = log N + Re (logDeriv (completedLFunction χ) 2) + Re (logDeriv (completedLFunction χ⁻¹) 2)`

Under `DirichletLZerosOnLine`, every term on the left is strictly positive, and the right-hand side
is bounded explicitly by `log N + 6`, yielding:

  `∑' ρ, m_ρ / ‖ρ‖^2 ≤ 3 * log N + 18`.
-/



open Complex Real Filter ArithmeticFunction DirichletCharacter
open scoped Topology Classical

namespace GRHLeastPrimeAP

lemma gammaReal_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv s).inv (inv_ne_zero
    (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  change DifferentiableAt ℂ (Complex.Gammaℝ⁻¹)⁻¹ s at h
  rwa [inv_inv] at h

/-! ### 1. Log-derivative of the functional equation -/

/-- Logarithmic derivative of the functional equation at `s = 2`:
`-logDeriv Λ(χ, -1) = log N + logDeriv Λ(χ⁻¹, 2)`. -/
lemma neg_logDeriv_completedLFunction_neg_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    -logDeriv (completedLFunction χ) (-1) = (Real.log (N : ℝ) : ℂ) + logDeriv (completedLFunction χ⁻¹) 2 := by
  have hne' : χ⁻¹ ≠ 1 := fun h => hne (by simpa using congrArg Inv.inv h)
  have hfun : (fun s : ℂ => completedLFunction χ (1 - s)) =
      fun s : ℂ => (N : ℂ) ^ (s - 1 / 2) * rootNumber χ * completedLFunction χ⁻¹ s :=
    funext hχ.completedLFunction_one_sub
  have hL : logDeriv (fun s : ℂ => completedLFunction χ (1 - s)) 2 =
      -logDeriv (completedLFunction χ) (-1) := by
    have hd : HasDerivAt (fun s : ℂ => completedLFunction χ (1 - s))
        (deriv (completedLFunction χ) (-1) * (-1)) 2 := by
      have h1 : HasDerivAt (completedLFunction χ) (deriv (completedLFunction χ) (-1)) (1 - 2) := by
        simpa [show (1 : ℂ) - 2 = -1 by norm_num] using
          (differentiable_completedLFunction hne (-1)).hasDerivAt
      simpa [show (1 : ℂ) - 2 = -1 by norm_num] using! h1.comp 2 ((hasDerivAt_const 2 (1 : ℂ)).sub (hasDerivAt_id 2))
    rw [logDeriv_apply, hd.deriv, show (1 : ℂ) - 2 = -1 by norm_num, logDeriv_apply]
    ring
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hpow_ne : (N : ℂ) ^ ((2 : ℂ) - 1 / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hNne h.1
  have hpow_d : HasDerivAt (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2))
      ((N : ℂ) ^ ((2 : ℂ) - 1 / 2) * Complex.log (N : ℂ)) 2 := by
    have h1 := ((hasDerivAt_id (2 : ℂ)).sub_const (1 / 2 : ℂ))
    simpa using! h1.const_cpow (Or.inl hNne)
  have hR : logDeriv (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2) * rootNumber χ * completedLFunction χ⁻¹ s) 2 =
      (Real.log (N : ℝ) : ℂ) + logDeriv (completedLFunction χ⁻¹) 2 := by
    have h1 := logDeriv_fun_mul
      (f := fun s : ℂ => (N : ℂ) ^ (s - 1 / 2) * rootNumber χ)
      (g := completedLFunction χ⁻¹) 2
      (mul_ne_zero hpow_ne (rootNumber_ne_zero_of_isPrimitive hχ hne))
      (completedLFunction_ne_zero_of_one_le_re hne' (by norm_num))
      (hpow_d.differentiableAt.mul_const _)
      (differentiable_completedLFunction hne' 2)
    have h2 : logDeriv (fun s : ℂ => (N : ℂ) ^ (s - 1 / 2) * rootNumber χ) 2 =
        (Real.log (N : ℝ) : ℂ) := by
      rw [logDeriv_mul_const _ _ (rootNumber_ne_zero_of_isPrimitive hχ hne),
        logDeriv_apply, hpow_d.deriv, mul_div_cancel_left₀ _ hpow_ne,
        ← Complex.ofReal_natCast, Complex.ofReal_log hNpos.le]
    rw [h1, h2]
  rw [← hL, hfun, hR]

/-! ### 2. Real-axis upper bound for `Re (logDeriv (completedLFunction χ) 2)` -/

lemma logDeriv_gammaFactor_eq {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (gammaFactor χ) s =
      if χ.Even then -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2)
      else -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlogpi : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hGammaℝ_ld : ∀ w : ℂ, 0 < w.re →
      logDeriv Complex.Gammaℝ w =
        -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (w / 2) := by
    intro w hw
    have hw2_ne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := fun m hm => by
      have := congrArg Complex.re hm
      simp at this
      linarith [show 0 ≤ (m : ℝ) from Nat.cast_nonneg m]
    have hpow_ne : (Real.pi : ℂ) ^ (-w / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hpi h.1
    have hG_ne : Complex.Gamma (w / 2) ≠ 0 := Complex.Gamma_ne_zero hw2_ne
    have hpow_d : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
        ((Real.pi : ℂ) ^ (-w / 2) * Complex.log (Real.pi : ℂ) * (-(1 / 2 : ℂ))) w := by
      have hlin : HasDerivAt (fun z : ℂ => -z / 2) (-(1 / 2 : ℂ)) w := by
        simpa [neg_div] using ((hasDerivAt_id w).neg).div_const (2 : ℂ)
      exact hlin.const_cpow (Or.inl hpi)
    have hG_d : HasDerivAt (fun z : ℂ => Complex.Gamma (z / 2))
        (deriv Complex.Gamma (w / 2) * (1 / 2 : ℂ)) w := by
      have h1 : HasDerivAt Complex.Gamma (deriv Complex.Gamma (w / 2)) (w / 2) :=
        (Complex.differentiableAt_Gamma _ hw2_ne).hasDerivAt
      simpa using! h1.comp w ((hasDerivAt_id w).div_const (2 : ℂ))
    have hfun : Complex.Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
      funext Complex.Gammaℝ_def
    rw [hfun, logDeriv_fun_mul w hpow_ne hG_ne hpow_d.differentiableAt hG_d.differentiableAt,
      logDeriv_apply, logDeriv_apply, hpow_d.deriv, hG_d.deriv,
      mul_assoc, mul_div_cancel_left₀ _ hpow_ne, hlogpi, Complex.digamma, logDeriv_apply]
    ring
  rcases χ.even_or_odd with hχ | hχ
  · simp only [hχ, ↓reduceIte]
    have hfun : gammaFactor χ = Complex.Gammaℝ := funext hχ.gammaFactor_def
    rw [hfun]; exact hGammaℝ_ld s hs
  · simp only [hχ.not_even, ↓reduceIte]
    have hfun : gammaFactor χ = fun z => Complex.Gammaℝ (z + 1) := funext hχ.gammaFactor_def
    rw [hfun, logDeriv_fun_comp (f := Complex.Gammaℝ) (g := fun z : ℂ => z + 1)
      (gammaReal_diff (by simp; linarith)) ((differentiableAt_id).add_const 1),
      (show deriv (fun z : ℂ => z + 1) s = 1 from ((hasDerivAt_id' s).add_const 1).deriv), mul_one]
    exact hGammaℝ_ld (s + 1) (by simp; linarith)

lemma re_logDeriv_completedLFunction_two_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) :
    (logDeriv (completedLFunction χ) 2).re ≤ 3 := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : completedLFunction χ =ᶠ[𝓝 (2 : ℂ)] fun s => LFunction χ s * gammaFactor χ s := by
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < (2 : ℂ).re)] with s hs
    exact completedLFunction_eq_mul_gammaFactor χ hs
  have hdiffG : DifferentiableAt ℂ (gammaFactor χ) 2 := by
    rcases χ.even_or_odd with hχ | hχ
    · have : gammaFactor χ = Complex.Gammaℝ := funext hχ.gammaFactor_def
      rw [this]; exact gammaReal_diff (by norm_num)
    · have : gammaFactor χ = fun z => Complex.Gammaℝ (z + 1) := funext hχ.gammaFactor_def
      rw [this]
      exact (gammaReal_diff (s := (2 : ℂ) + 1) (by norm_num)).comp 2
        ((differentiableAt_id).add_const (1 : ℂ))
  have hld : logDeriv (completedLFunction χ) 2 =
      logDeriv (LFunction χ) 2 + logDeriv (gammaFactor χ) 2 := by
    rw [(logDeriv_congr_nhds hev).eq_of_nhds]
    exact logDeriv_mul 2
      (LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by norm_num))
      (gammaFactor_ne_zero_of_pos_re χ (by norm_num))
      (differentiable_LFunction hne 2) hdiffG
  rw [hld, Complex.add_re]
  -- Bound Re(logDeriv (LFunction χ) 2) ≤ 2 via LSeries of Λ
  have hL_bound : (logDeriv (LFunction χ) 2).re ≤ 2 := by
    have hL := χ.LSeries_twist_vonMangoldt_eq (s := 2) (by norm_num)
    rw [← LFunction_eq_LSeries χ (by norm_num), ← deriv_LFunction_eq_deriv_LSeries χ (by norm_num)] at hL
    have hldL : logDeriv (LFunction χ) 2 = -LSeries (fun n => χ n * (Λ n : ℂ)) 2 := by
      rw [logDeriv_apply]
      change LSeries (fun n => χ n * (Λ n : ℂ)) 2 = -deriv (LFunction χ) 2 / LFunction χ 2 at hL
      rw [hL, neg_div, neg_neg]
    rw [hldL]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg, LSeries]
    have hsum : Summable (fun n : ℕ => (Λ n : ℝ) / (n : ℝ) ^ 2) := by
      have h1 := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      · simp [hn, ArithmeticFunction.vonMangoldt_nonneg]
    have hle : ‖∑' n : ℕ, LSeries.term (fun n => χ n * (Λ n : ℂ)) 2 n‖ ≤
        ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 := by
      refine (norm_tsum_le_tsum_norm (χ.LSeriesSummable_twist_vonMangoldt (by norm_num)).norm).trans ?_
      refine Summable.tsum_le_tsum (fun n => ?_)
        (χ.LSeriesSummable_twist_vonMangoldt (by norm_num)).norm hsum
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      · rw [LSeries.norm_term_eq, ite_eq_right hn, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        rw [show (2 : ℂ).re = 2 by norm_num, Real.rpow_two]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
          (by positivity)
    refine hle.trans ?_
    -- Bound the tail by telescoping differences of 2/√n.
    have hlog_le_sqrt : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hn0 (1 / 2 : ℝ)) two_pos)
      rw [Real.log_div (Real.rpow_pos_of_pos hn0 (1 / 2 : ℝ)).ne' two_ne_zero, Real.log_rpow hn0] at h2
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hterm_le : ∀ n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 ≤
        if n ≤ 1 then 0 else ((n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      intro n
      split_ifs with hn
      · interval_cases n <;> simp
      · push Not at hn
        have hn0 : (0 : ℝ) < n := by positivity
        have hΛ : Λ n ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          (ArithmeticFunction.vonMangoldt_le_log).trans (hlog_le_sqrt n (by omega))
        calc (Λ n : ℝ) / (n : ℝ) ^ 2
            ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
              rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) by norm_cast]
              exact div_le_div_of_nonneg_right hΛ (by positivity)
          _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_sub hn0]; congr 1; norm_num
    have hsum_tail : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      refine (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).of_nonneg_of_le
        (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl])
    refine (Summable.tsum_le_tsum hterm_le hsum hsum_tail).trans ?_
    -- Compare `∑_{n ≥ 2} n^(-3/2)` to `2 * ∑_{n ≥ 2} ((n-1)^(-1/2) - n^(-1/2)) = 2`!
    have htele : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 * (((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      intro k
      set a : ℝ := ((k + 1 : ℕ) : ℝ)
      set b : ℝ := ((k + 2 : ℕ) : ℝ)
      have ha : 0 < a := by positivity
      have hb : b = a + 1 := by simp [a, b]; ring
      have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by linarith)
      have hpow_half : ∀ x : ℝ, 0 < x → x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := fun x hx => by
        rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
      have hpow_32 : b ^ (-(3 / 2 : ℝ)) = (b * Real.sqrt b)⁻¹ := by
        rw [Real.rpow_neg (by linarith), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by linarith), Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow_32, hpow_half a ha, hpow_half b (by linarith)]
      have hdiff : (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ =
          1 / (Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a)) := by
        have hsq : Real.sqrt b ^ 2 - Real.sqrt a ^ 2 = 1 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt ha.le, hb]; ring
        field_simp [hsqa.ne', hsqb.ne']
        nlinarith [hsq]
      rw [hdiff]
      have hden_le : Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a) ≤ 2 * (b * Real.sqrt b) := by
        have hle : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
        have hsb2 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (by linarith)
        calc
          _ ≤ Real.sqrt b * Real.sqrt b * (Real.sqrt b + Real.sqrt b) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hle hsqb.le)
              (by linarith only [hle]) (by positivity) (by positivity)
          _ = 2 * (b * Real.sqrt b) := by rw [hsb2]; ring
      rw [mul_one_div, inv_eq_one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
    have htsum_eq : ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) =
        ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← hsum_tail.sum_add_tsum_nat_add 2]
      simp [Finset.sum_range_succ]
    rw [htsum_eq]
    have hsum_k : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
    refine hsum_k.tsum_le_of_sum_range_le fun M => ?_
    calc ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑ k ∈ Finset.range M,
            2 * (((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
          Finset.sum_le_sum fun k _ => htele k
      _ = 2 * ∑ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((k + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ = 2 * (((0 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [Finset.sum_range_sub' (fun k => ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) M]
      _ ≤ 2 := by
          have h1 : ((0 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by norm_num
          have h2 : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
          linarith
  -- Bound Re(logDeriv (gammaFactor χ) 2) ≤ 1 via P4.bounds
  have hG_bound : (logDeriv (gammaFactor χ) 2).re ≤ 1 := by
    rw [logDeriv_gammaFactor_eq χ (by norm_num)]
    have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
    split_ifs with heven
    · have h1 : Complex.digamma ((2 : ℂ) / 2) = (-Real.eulerMascheroniConstant : ℂ) := by
        rw [div_self two_ne_zero, Complex.digamma_one]
      rw [h1]
      simp only [add_re, mul_re, neg_re, div_ofNat_re, one_re, ofReal_re, neg_im,
        div_ofNat_im, one_im, zero_div, neg_zero, ofReal_im, mul_zero, sub_zero]
      have hγ : 0 < Real.eulerMascheroniConstant := by
        linarith [Real.one_half_lt_eulerMascheroniConstant]
      linarith
    · have h32 : ((2 : ℂ) + 1) / 2 = (((3 / 2 : ℝ)) : ℂ) := by push_cast; ring
      rw [h32, SchoenfeldRH.P4.digamma_ofReal_eq (by norm_num)]
      have hψ := (SchoenfeldRH.P4.bounds (x := (3 / 2 : ℝ)) (by norm_num)).2
      have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      simp only [add_re, mul_re, neg_re, div_ofNat_re, one_re, ofReal_re, neg_im,
        div_ofNat_im, one_im, zero_div, neg_zero, ofReal_im, mul_zero, sub_zero]
      linarith
  linarith

/-! ### 3. Main zero-sum bound under `DirichletLZerosOnLine` -/

/-- Under `DirichletLZerosOnLine`, every primitive non-principal character `χ` mod `N` satisfies
`∑' ρ, m_ρ / ‖ρ‖^2 ≤ 3 * log N + 18`. -/
theorem tsum_completedLFunction_zero_inv_norm_sq_le
    (hGRH : DirichletLZerosOnLine) {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) ∧
    ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
        (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2
      ≤ 3 * Real.log (N : ℝ) + 18 := by
  have hsum2 : Summable (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
      (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    simpa [Real.rpow_two] using
      summable_completedLFunction_zeros_rpow hχ hne (τ := 2) (by norm_num)
  refine ⟨hsum2, ?_⟩
  have hH2 := hasSum_logDeriv_completedLFunction hχ hne
    (completedLFunction_ne_zero_of_one_le_re hne (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re))
  have hHm1 := hasSum_logDeriv_completedLFunction hχ hne
    (completedLFunction_ne_zero_of_re_le_zero hχ hne (by norm_num : (-1 : ℂ).re ≤ 0))
  have hsub := hH2.sub hHm1
  have hsub_re := Complex.hasSum_re hsub
  -- Simplify RHS real part using functional equation
  have hrhs_eq : ((logDeriv (completedLFunction χ) 2 - logDeriv (completedLFunction χ) 0) -
      (logDeriv (completedLFunction χ) (-1) - logDeriv (completedLFunction χ) 0)).re
      = Real.log (N : ℝ) + (logDeriv (completedLFunction χ) 2).re +
        (logDeriv (completedLFunction χ⁻¹) 2).re := by
    have h1 : (logDeriv (completedLFunction χ) 2 - logDeriv (completedLFunction χ) 0) -
        (logDeriv (completedLFunction χ) (-1) - logDeriv (completedLFunction χ) 0)
        = logDeriv (completedLFunction χ) 2 + (-logDeriv (completedLFunction χ) (-1)) := by ring
    rw [h1, neg_logDeriv_completedLFunction_neg_one hχ hne]
    simp only [add_re, ofReal_re]
    ring
  rw [hrhs_eq] at hsub_re
  -- Simplify LHS term under GRH: Re(1/(2-ρ) - 1/(-1-ρ)) = 3 / (9/4 + (Im ρ)^2) ≥ (1/3) / ‖ρ‖^2
  have hterm_ge : ∀ ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
      (1 / 3 : ℝ) * ((analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
        ≤ ((analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (2 - ρ) + 1 / ρ) -
            (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (-1 - ρ) + 1 / ρ)).re := by
    intro ρ
    have hstrip := completedLFunction_zero_re_mem hχ hne ρ.2
    have hL0 := LFunction_eq_zero_of_completedLFunction_eq_zero hχ hne ρ.2
    have hre : (ρ : ℂ).re = 1 / 2 := hGRH N χ ρ hstrip.1 hstrip.2 hL0
    have halg : (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (2 - ρ) + 1 / ρ) -
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (-1 - ρ) + 1 / ρ)
        = (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (2 - ρ) + 1 / (1 + ρ)) := by
      have hneg : (-1 : ℂ) - ρ = -(1 + ρ) := by ring
      rw [hneg, div_neg]
      ring
    rw [halg, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.add_re]
    have hns1 : Complex.normSq (2 - (ρ : ℂ)) = 9 / 4 + (ρ : ℂ).im ^ 2 := by
      rw [Complex.normSq_apply]; simp [hre]; ring
    have hns2 : Complex.normSq (1 + (ρ : ℂ)) = 9 / 4 + (ρ : ℂ).im ^ 2 := by
      rw [Complex.normSq_apply]; simp [hre]; ring
    have hre1 : (1 / (2 - (ρ : ℂ))).re = (3 / 2) / (9 / 4 + (ρ : ℂ).im ^ 2) := by
      rw [one_div, Complex.inv_re, hns1]; simp [hre]; ring
    have hre2 : (1 / (1 + (ρ : ℂ))).re = (3 / 2) / (9 / 4 + (ρ : ℂ).im ^ 2) := by
      rw [one_div, Complex.inv_re, hns2]; simp [hre]; ring
    rw [hre1, hre2]
    have hnsρ : ‖(ρ : ℂ)‖ ^ 2 = 1 / 4 + (ρ : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre]; ring
    rw [hnsρ]
    have hpos1 : (0 : ℝ) < 1 / 4 + (ρ : ℂ).im ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < 9 / 4 + (ρ : ℂ).im ^ 2 := by positivity
    have h9 : 9 / 4 + (ρ : ℂ).im ^ 2 ≤ 9 * (1 / 4 + (ρ : ℂ).im ^ 2) := by nlinarith
    have hineq : (1 / 3 : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2) ≤
        (3 / 2) / (9 / 4 + (ρ : ℂ).im ^ 2) + (3 / 2) / (9 / 4 + (ρ : ℂ).im ^ 2) := by
      rw [← add_div, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
      exact (div_le_div_iff₀ hpos1 hpos2).2 (by nlinarith)
    have hm_nn : (0 : ℝ) ≤ (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) := Nat.cast_nonneg _
    calc (1 / 3 : ℝ) * ((analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2))
        = (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) * ((1 / 3 : ℝ) / (1 / 4 + (ρ : ℂ).im ^ 2)) := by ring
      _ ≤ (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) *
            ((3 / 2) / (9 / 4 + (ρ : ℂ).im ^ 2) + (3 / 2) / (9 / 4 + (ρ : ℂ).im ^ 2)) :=
          mul_le_mul_of_nonneg_left hineq hm_nn
  have hsum_le := Summable.tsum_le_tsum hterm_ge (hsum2.mul_left (1 / 3)) hsub_re.summable
  rw [tsum_mul_left, hsub_re.tsum_eq] at hsum_le
  have h2le := re_logDeriv_completedLFunction_two_le hne
  have hinv : χ⁻¹ ≠ 1 := fun h => hne (by simpa using congrArg Inv.inv h)
  have h2inv := re_logDeriv_completedLFunction_two_le hinv
  linarith

end GRHLeastPrimeAP

#print axioms GRHLeastPrimeAP.neg_logDeriv_completedLFunction_neg_one
#print axioms GRHLeastPrimeAP.logDeriv_gammaFactor_eq
#print axioms GRHLeastPrimeAP.re_logDeriv_completedLFunction_two_le
#print axioms GRHLeastPrimeAP.tsum_completedLFunction_zero_inv_norm_sq_le
