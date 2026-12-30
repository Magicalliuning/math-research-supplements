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

import GRHLeastPrimeAP.TentWeight
import SchoenfeldRH.Explicit.Formula
import SchoenfeldRH.ZeroSum.Basic

open Complex MeasureTheory Set Filter Real ArithmeticFunction DirichletCharacter
open SchoenfeldRH.Explicit
open scoped Classical Topology

namespace GRHLeastPrimeAP

private lemma trivZero_add_half_ne_zero (k : ℕ) : trivZero k + (1 / 2 : ℝ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [trivZero] at this
  linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]

lemma tsum_inv_nat_add_one_sq_le :
    ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    exact hasSum_zeta_two.summable
  have heq : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [← hsum.sum_add_tsum_nat_add 1]
    simp [Nat.cast_add, Nat.cast_one]
  rw [heq]
  have hpi : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
    exact hasSum_zeta_two.tsum_eq
  rw [hpi]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

/-! ### 2. Untwisted tent sum (principal character / Riemann zeta) -/

/-- Under `RiemannHypothesis`, for all `m ≥ 1`,
`‖∑_{0 < n < 16m} Λ(n) * tentWeight m n - 7 * m‖ ≤ √m + 25`. -/
theorem tentSum_vonMangoldt_bound (hRH : RiemannHypothesis) {m : ℕ} (hm : 1 ≤ m) :
    ‖((∑ n ∈ Finset.Ioo 0 (16 * m), (Λ n : ℝ) * tentWeight m n : ℝ) : ℂ) - 7 * (m : ℂ)‖
      ≤ Real.sqrt m + 25 := by
  have h16 : 1 ≤ 16 * m := by omega
  have h4 : 1 ≤ 4 * m := by omega
  have hF16 := explicit_formula_mu (16 * m) h16 (1 / 2) (Or.inl (by norm_num)) trivZero_add_half_ne_zero
  have hF4 := explicit_formula_mu (4 * m) h4 (1 / 2) (Or.inl (by norm_num)) trivZero_add_half_ne_zero
  have hF1 := explicit_formula_mu m hm (1 / 2) (Or.inl (by norm_num)) trivZero_add_half_ne_zero
  -- Combine 2 * F(16m) - 3 * F(4m) + F(m)
  have hlhs : ((∑ n ∈ Finset.Ioo 0 (16 * m), (Λ n : ℝ) * tentWeight m n : ℝ) : ℂ) =
      2 * ((∑ n ∈ Finset.Ioo 0 (16 * m),
          (Λ n : ℝ) * (1 - ((n : ℝ) / (16 * m : ℕ)) ^ (1 / 2 : ℝ)) : ℝ) : ℂ)
      - 3 * ((∑ n ∈ Finset.Ioo 0 (4 * m),
          (Λ n : ℝ) * (1 - ((n : ℝ) / (4 * m : ℕ)) ^ (1 / 2 : ℝ)) : ℝ) : ℂ)
      + ((∑ n ∈ Finset.Ioo 0 m,
          (Λ n : ℝ) * (1 - ((n : ℝ) / (m : ℕ)) ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
    have h := sum_tentWeight_eq (fun n => (Λ n : ℂ)) m
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using h
  have htsumZ :
      2 * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE (16 * m : ℕ) (1 / 2) ρ)
      - 3 * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE (4 * m : ℕ) (1 / 2) ρ)
      + (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE m (1 / 2) ρ)
      = ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * tentPairE m ρ := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hF16.1.mul_left 2).tsum_sub (hF4.1.mul_left 3),
      ← ((hF16.1.mul_left 2).sub (hF4.1.mul_left 3)).tsum_add hF1.1]
    congr 1; funext ρ
    rw [← tentPairE_eq_comb m hm ρ]; ring
  have htsumT :
      2 * (∑' k : ℕ, pairE (16 * m : ℕ) (1 / 2) (trivZero k))
      - 3 * (∑' k : ℕ, pairE (4 * m : ℕ) (1 / 2) (trivZero k))
      + (∑' k : ℕ, pairE m (1 / 2) (trivZero k))
      = ∑' k : ℕ, tentPairE m (trivZero k) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hF16.2.1.mul_left 2).tsum_sub (hF4.2.1.mul_left 3),
      ← ((hF16.2.1.mul_left 2).sub (hF4.2.1.mul_left 3)).tsum_add hF1.2.1]
    congr 1; funext k
    exact tentPairE_eq_comb m hm (trivZero k)
  have hid : ((∑ n ∈ Finset.Ioo 0 (16 * m), (Λ n : ℝ) * tentWeight m n : ℝ) : ℂ) - 7 * (m : ℂ)
      = -(∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * tentPairE m ρ)
        - ∑' k : ℕ, tentPairE m (trivZero k) := by
    have hmain := tentPairE_eq_comb m hm 1
    rw [tentPairE_one] at hmain
    have hcc := tent_const_cancel m hm
    rw [hlhs, hF16.2.2, hF4.2.2, hF1.2.2]
    linear_combination hmain - (Real.log (2 * Real.pi) : ℂ) * hcc - htsumZ - htsumT
  rw [hid]
  have hZ_norm : ‖∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * tentPairE m ρ‖ ≤ Real.sqrt m := by
    have hsum_inv := SchoenfeldRH.summable_zero_inv_norm_sq hRH
    have hdom : Summable fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        8 * Real.sqrt m * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) :=
      hsum_inv.mul_left (8 * Real.sqrt m)
    have hle : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
        ‖(analyticOrderNatAt riemannXi ρ : ℂ) * tentPairE m ρ‖ ≤
          8 * Real.sqrt m * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
      intro ρ
      rw [norm_mul, Complex.norm_natCast]
      have hre := SchoenfeldRH.riemannXi_zero_re_of_RH hRH ρ.2
      have hb := norm_tentPairE_of_re_eq_half hm hre
      calc (analyticOrderNatAt riemannXi ρ : ℝ) * ‖tentPairE m ρ‖
          ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (8 * Real.sqrt m / ‖(ρ : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
        _ = 8 * Real.sqrt m * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    refine (norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans ?_
    refine (Summable.tsum_le_tsum hle (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hdom).trans ?_
    rw [tsum_mul_left]
    have h20 := SchoenfeldRH.tsum_zero_inv_norm_sq_le hRH
    nlinarith [Real.sqrt_nonneg m]
  have hT_norm : ‖∑' k : ℕ, tentPairE m (trivZero k)‖ ≤ 25 := by
    have hdom : Summable fun k : ℕ => 12 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
      SchoenfeldRH.P4.summable_base.mul_left 12
    have hle : ∀ k : ℕ, ‖tentPairE m (trivZero k)‖ ≤ 12 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      intro k
      have hk1 : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
      have heq : trivZero k = -(((2 * ((k : ℝ) + 1) : ℝ)) : ℂ) := by simp [trivZero] <;> ring
      rw [heq]
      refine (norm_tentPairE_neg_nat hm hk1).trans ?_
      have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_left (by norm_num) hpos
        (pow_le_pow_left₀ (by positivity) (by linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]) 2)
    refine (norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans ?_
    refine (Summable.tsum_le_tsum hle (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hdom).trans ?_
    rw [tsum_mul_left]
    linarith [tsum_inv_nat_add_one_sq_le]
  calc ‖-(∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * tentPairE m ρ)
        - ∑' k : ℕ, tentPairE m (trivZero k)‖
      ≤ ‖-(∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * tentPairE m ρ)‖
        + ‖∑' k : ℕ, tentPairE m (trivZero k)‖ := norm_sub_le _ _
    _ = ‖∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * tentPairE m ρ‖
        + ‖∑' k : ℕ, tentPairE m (trivZero k)‖ := by rw [norm_neg]
    _ ≤ Real.sqrt m + 25 := add_le_add hZ_norm hT_norm

end GRHLeastPrimeAP

#print axioms GRHLeastPrimeAP.tentSum_vonMangoldt_bound
