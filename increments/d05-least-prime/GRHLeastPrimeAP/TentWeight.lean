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

import GRHLeastPrimeAP.TentReduction
import SchoenfeldRH.Explicit.Weighted

/-!
# Properties of the Three-Point `μ = 1/2` Tent Weight and Its Perron Integrals

For `m ≥ 1`, `tentWeight m n` equals
`2 (1 - √(n / 16m))₊ - 3 (1 - √(n / 4m))₊ + (1 - √(n / m))₊`.

This file proves:
1. The support and positivity estimates are imported from TentReduction.
2. `sum_tentWeight_eq`: decomposing `∑_{0 < n < 16m} a n * tentWeight m n` as `2 S(16m) - 3 S(4m) + S(m)`;
3. `tent_const_cancel`: `2 (1 - (16m)^{-1/2}) - 3 (1 - (4m)^{-1/2}) + (1 - m^{-1/2}) = 0`;
4. `tentPairE` and `tent_pairE_eq`: cancelling the `N^{-1/2}` pole term in `pairE N (1/2) w`;
-/



open Complex MeasureTheory Set Filter Real
open SchoenfeldRH.Explicit

namespace GRHLeastPrimeAP

lemma sum_tentWeight_eq (a : ℕ → ℂ) (m : ℕ) :
    ∑ n ∈ Finset.Ioo 0 (16 * m), a n * (tentWeight m n : ℂ)
      = 2 * (∑ n ∈ Finset.Ioo 0 (16 * m),
            a n * ((1 - ((n : ℝ) / (16 * m : ℕ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
        - 3 * (∑ n ∈ Finset.Ioo 0 (4 * m),
            a n * ((1 - ((n : ℝ) / (4 * m : ℕ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
        + (∑ n ∈ Finset.Ioo 0 m,
            a n * ((1 - ((n : ℝ) / (m : ℕ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
  have hS4 : ∑ n ∈ Finset.Ioo 0 (4 * m),
        a n * ((1 - ((n : ℝ) / (4 * m : ℕ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      = ∑ n ∈ Finset.Ioo 0 (16 * m),
        if n < 4 * m then a n * ((1 - ((n : ℝ) / (4 * m : ℕ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioo]; omega
  have hS1 : ∑ n ∈ Finset.Ioo 0 m,
        a n * ((1 - ((n : ℝ) / (m : ℕ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      = ∑ n ∈ Finset.Ioo 0 (16 * m),
        if n < m then a n * ((1 - ((n : ℝ) / (m : ℕ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioo]; omega
  rw [hS4, hS1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn16 : n < 16 * m := (Finset.mem_Ioo.1 hn).2
  unfold tentWeight
  simp only [hn16, ↓reduceIte]
  split_ifs <;> push_cast <;> ring

/-- Exact cancellation of `N^(-1/2)` in `2 (16m)^(-1/2) - 3 (4m)^(-1/2) + m^(-1/2) = 0`. -/
lemma tent_inv_sqrt_cancel (m : ℕ) (hm : 1 ≤ m) :
    2 * ((16 * m : ℕ) : ℂ) ^ (-(1 / 2 : ℂ))
      - 3 * ((4 * m : ℕ) : ℂ) ^ (-(1 / 2 : ℂ))
      + (m : ℂ) ^ (-(1 / 2 : ℂ)) = 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : ∀ k : ℕ, ((k : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) = (((k : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    intro k
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg k)]
    push_cast; rfl
  rw [hcast, hcast, hcast]
  norm_cast
  have h16 : ((16 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (-(1 / 2 : ℝ)) / 4 := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    have : ((16 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
      rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [this]; ring
  have h4 : ((4 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (-(1 / 2 : ℝ)) / 2 := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    have : ((4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [this]; ring
  rw [h16, h4]
  ring

/-- Constant cancellation for the three-point `μ = 1/2` Perron kernel. -/
lemma tent_const_cancel (m : ℕ) (hm : 1 ≤ m) :
    2 * (((1 - ((16 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      - 3 * (((1 - ((4 * m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      + (((1 - ((m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) = 0 := by
  have h := tent_inv_sqrt_cancel m hm
  have hcast : ∀ k : ℕ, ((k : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) = (((k : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    intro k
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg k)]
    push_cast; rfl
  simp only [hcast] at h
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination -h

/-- The three-point linear combination of `pairE N (1/2) w`, with the `N^(-1/2)` terms cancelled. -/
noncomputable def tentPairE (m : ℕ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (2 * ((16 * m : ℕ) : ℂ) ^ w - 3 * ((4 * m : ℕ) : ℂ) ^ w + (m : ℂ) ^ w) /
    (w * (w + 1 / 2))

lemma tentPairE_eq_comb (m : ℕ) (hm : 1 ≤ m) (w : ℂ) :
    2 * pairE (16 * m : ℕ) (1 / 2) w - 3 * pairE (4 * m : ℕ) (1 / 2) w + pairE (m : ℕ) (1 / 2) w
      = tentPairE m w := by
  unfold pairE tentPairE
  have hc := tent_inv_sqrt_cancel m hm
  have h1 : ((((1 / 2 : ℝ) : ℂ)) : ℂ) = (1 / 2 : ℂ) := by norm_num
  simp only [h1, Complex.ofReal_natCast]
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← add_div]
  congr 1
  linear_combination -(1 / 2 : ℂ) * hc

/-- Main term evaluation at `w = 1`: `tentPairE m 1 = 7 * m`. -/
lemma tentPairE_one (m : ℕ) : tentPairE m 1 = 7 * (m : ℂ) := by
  unfold tentPairE
  simp only [cpow_one, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Norm bound for `tentPairE m w` when `w.re = 1 / 2`: `‖tentPairE m w‖ ≤ 8 * √m / ‖w‖ ^ 2`. -/
lemma norm_tentPairE_of_re_eq_half {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : w.re = 1 / 2) :
    ‖tentPairE m w‖ ≤ 8 * Real.sqrt m / ‖w‖ ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h16 : (0 : ℝ) < (16 * m : ℕ) := by positivity
  have h4 : (0 : ℝ) < (4 * m : ℕ) := by positivity
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => by rw [h] at hw; norm_num at hw)
  have hnorm_w1 : ‖w‖ ≤ ‖w + 1 / 2‖ := by
    have hsq : ‖w‖ ^ 2 ≤ ‖w + 1 / 2‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hw]; nlinarith
    nlinarith [norm_nonneg w, norm_nonneg (w + 1 / 2)]
  have hden : ‖w‖ ^ 2 ≤ ‖w * (w + 1 / 2)‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left hnorm_w1 (norm_nonneg w)
  have hpow : ∀ k : ℕ, 0 < (k : ℝ) → ‖((k : ℕ) : ℂ) ^ w‖ = Real.sqrt k := by
    intro k hk
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk, hw, Real.sqrt_eq_rpow]
  have hnum : ‖2 * ((16 * m : ℕ) : ℂ) ^ w - 3 * ((4 * m : ℕ) : ℂ) ^ w + (m : ℂ) ^ w‖
      ≤ 15 * Real.sqrt m := by
    calc ‖2 * ((16 * m : ℕ) : ℂ) ^ w - 3 * ((4 * m : ℕ) : ℂ) ^ w + (m : ℂ) ^ w‖
        ≤ ‖2 * ((16 * m : ℕ) : ℂ) ^ w - 3 * ((4 * m : ℕ) : ℂ) ^ w‖ + ‖(m : ℂ) ^ w‖ :=
          norm_add_le _ _
      _ ≤ (‖(2 : ℂ) * ((16 * m : ℕ) : ℂ) ^ w‖ + ‖(3 : ℂ) * ((4 * m : ℕ) : ℂ) ^ w‖) +
            ‖(m : ℂ) ^ w‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 2 * Real.sqrt (16 * m : ℕ) + 3 * Real.sqrt (4 * m : ℕ) + Real.sqrt m := by
          simp only [norm_mul, Complex.norm_ofNat, hpow _ h16, hpow _ h4, hpow _ hm0]
      _ = 15 * Real.sqrt m := by
          have hs16 : Real.sqrt (16 * m : ℕ) = 4 * Real.sqrt m := by
            rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
            norm_num
          have hs4 : Real.sqrt (4 * m : ℕ) = 2 * Real.sqrt m := by
            rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
            norm_num
          rw [hs16, hs4]; ring
  unfold tentPairE
  rw [norm_div, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc (1 / 2 : ℝ) * ‖2 * ((16 * m : ℕ) : ℂ) ^ w - 3 * ((4 * m : ℕ) : ℂ) ^ w + (m : ℂ) ^ w‖ /
        ‖w * (w + 1 / 2)‖
      ≤ (1 / 2 : ℝ) * (15 * Real.sqrt m) / ‖w‖ ^ 2 := by
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) hden
    _ ≤ 8 * Real.sqrt m / ‖w‖ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Real.sqrt_nonneg m]

/-- Norm bound for `tentPairE m w` when `w = -((k : ℝ))` with `k ≥ 1`:
`‖tentPairE m (-k)‖ ≤ 12 / (k ^ 2)` (for `m ≥ 1`). -/
lemma norm_tentPairE_neg_nat {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 1 ≤ r) :
    ‖tentPairE m (-(r : ℂ))‖ ≤ 12 / r ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h16 : (1 : ℝ) ≤ (16 * m : ℕ) := by exact_mod_cast (show 1 ≤ 16 * m by omega)
  have h4 : (1 : ℝ) ≤ (4 * m : ℕ) := by exact_mod_cast (show 1 ≤ 4 * m by omega)
  have hpow_le : ∀ k : ℕ, (1 : ℝ) ≤ k → ‖((k : ℕ) : ℂ) ^ (-(r : ℂ))‖ ≤ 1 := by
    intro k hk
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < k)]
    simp only [neg_re, ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hk (by linarith)
  have hnum : ‖2 * ((16 * m : ℕ) : ℂ) ^ (-(r : ℂ)) - 3 * ((4 * m : ℕ) : ℂ) ^ (-(r : ℂ)) +
      (m : ℂ) ^ (-(r : ℂ))‖ ≤ 6 := by
    calc _ ≤ ‖(2 : ℂ) * ((16 * m : ℕ) : ℂ) ^ (-(r : ℂ)) -
              (3 : ℂ) * ((4 * m : ℕ) : ℂ) ^ (-(r : ℂ))‖ + ‖(m : ℂ) ^ (-(r : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ (‖(2 : ℂ) * ((16 * m : ℕ) : ℂ) ^ (-(r : ℂ))‖ +
            ‖(3 : ℂ) * ((4 * m : ℕ) : ℂ) ^ (-(r : ℂ))‖) + ‖(m : ℂ) ^ (-(r : ℂ))‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ 2 * 1 + 3 * 1 + 1 := by
          simp only [norm_mul, Complex.norm_ofNat]
          linarith [hpow_le _ h16, hpow_le _ h4, hpow_le _ hm1]
      _ = 6 := by norm_num
  have hden : r ^ 2 / 2 ≤ ‖(-(r : ℂ)) * (-(r : ℂ) + 1 / 2)‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h2 : (-(r : ℂ) + 1 / 2) = (((1 / 2 - r : ℝ)) : ℂ) := by push_cast; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    nlinarith
  unfold tentPairE
  rw [norm_div, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hpos : 0 < r ^ 2 / 2 := by positivity
  calc (1 / 2 : ℝ) * _ / ‖(-(r : ℂ)) * (-(r : ℂ) + 1 / 2)‖
      ≤ (1 / 2 : ℝ) * 6 / (r ^ 2 / 2) :=
        div_le_div₀ (by positivity) (by linarith) hpos hden
    _ = 6 / r ^ 2 := by ring
    _ ≤ 12 / r ^ 2 := by gcongr; norm_num

end GRHLeastPrimeAP

#print axioms GRHLeastPrimeAP.sum_tentWeight_eq
#print axioms GRHLeastPrimeAP.tent_const_cancel
#print axioms GRHLeastPrimeAP.tentPairE_eq_comb
#print axioms GRHLeastPrimeAP.tentPairE_one
#print axioms GRHLeastPrimeAP.norm_tentPairE_of_re_eq_half
#print axioms GRHLeastPrimeAP.norm_tentPairE_neg_nat
