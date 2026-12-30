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
module

public import Mathlib.NumberTheory.ZetaValues
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.StripBounds
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.ExpGrowth

/-!
# Order-One Growth and Hadamard Factorization for Primitive Dirichlet Completed L-Functions

For any primitive non-principal Dirichlet character `χ : DirichletCharacter ℂ N` (`χ ≠ 1`), this
file proves:
1. `weakFEPair_norm_Λ₀_le_of_re_mem_Icc`: every `WeakFEPair.Λ₀` is uniformly bounded on any closed
   vertical strip `σ₁ ≤ Re(s) ≤ σ₂` directly from its globally convergent Mellin integral;
2. `completedLFunction_bounded_on_strip`: `completedLFunction χ` is bounded on `-1 ≤ Re(s) ≤ 2`;
3. `completedLFunction_entireOfOrderAtMost_one`: `completedLFunction χ` has order at most `1`;
4. `completedLFunction_zero_ne_zero` and `completedLFunction_zero_re_mem`: all zeros of
   `completedLFunction χ` lie in the open critical strip `0 < Re(ρ) < 1`;
5. `summable_completedLFunction_zeros_rpow` and `hasSum_logDeriv_completedLFunction`:
   `∑' ρ, m_ρ / ‖ρ‖^τ < ∞` for `τ > 1`, and
   `logDeriv (completedLFunction χ) s - logDeriv (completedLFunction χ) 0 = ∑' ρ, m_ρ (1/(s-ρ) + 1/ρ)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Real DirichletCharacter

namespace GRHLeastPrimeAP

/-! ### 1. Uniform vertical-strip bound for any `WeakFEPair.Λ₀` -/

lemma weakFEPair_norm_Λ₀_le_of_re_mem_Icc (P : WeakFEPair ℂ) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖P.Λ₀ s‖ ≤ M := by
  have h1 : MellinConvergent P.f_modif (σ₁ : ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (σ₁ : ℂ)).1
  have h2 : MellinConvergent P.f_modif (σ₂ : ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (σ₂ : ℂ)).1
  have hint1 : IntegrableOn (fun t : ℝ => t ^ (σ₁ - 1) * ‖P.f_modif t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun (s := Ioi (0 : ℝ)) h1.norm (fun t ht => ?_) measurableSet_Ioi
    change 0 < t at ht
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, ofReal_re,
      one_re]
  have hint2 : IntegrableOn (fun t : ℝ => t ^ (σ₂ - 1) * ‖P.f_modif t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun (s := Ioi (0 : ℝ)) h2.norm (fun t ht => ?_) measurableSet_Ioi
    change 0 < t at ht
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, ofReal_re,
      one_re]
  have hdom : IntegrableOn (fun t : ℝ => (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ‖P.f_modif t‖) (Ioi 0) := by
    refine (hint1.add hint2).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, add_mul]
  refine ⟨∫ t in Ioi 0, (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ‖P.f_modif t‖,
    setIntegral_nonneg measurableSet_Ioi fun t ht => by change 0 < t at ht; positivity, fun s hs1 hs2 => ?_⟩
  rw [WeakFEPair.Λ₀, mellin]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hs_int : MellinConvergent P.f_modif s :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  refine setIntegral_mono_on hs_int.norm hdom measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  have hpow : t ^ (s.re - 1) ≤ t ^ (σ₁ - 1) + t ^ (σ₂ - 1) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have hle : t ^ (s.re - 1) ≤ t ^ (σ₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      linarith [Real.rpow_nonneg ht.le (σ₂ - 1)]
    · have hle : t ^ (s.re - 1) ≤ t ^ (σ₂ - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      linarith [Real.rpow_nonneg ht.le (σ₁ - 1)]
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

lemma completedHurwitzZetaEven₀_bounded_on_strip (a : UnitAddCircle) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
      ‖HurwitzZeta.completedHurwitzZetaEven₀ a s‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ :=
    weakFEPair_norm_Λ₀_le_of_re_mem_Icc (HurwitzZeta.hurwitzEvenFEPair a)
      (σ₁ := -(1 / 2)) (σ₂ := 1) (by norm_num)
  refine ⟨M / 2, by positivity, fun s hs1 hs2 => ?_⟩
  rw [HurwitzZeta.completedHurwitzZetaEven₀, norm_div, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right (hM (s / 2) ?_ ?_) (by norm_num)
  · simp; linarith
  · simp; linarith

lemma completedHurwitzZetaOdd_bounded_on_strip (a : UnitAddCircle) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 →
      ‖HurwitzZeta.completedHurwitzZetaOdd a s‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ :=
    weakFEPair_norm_Λ₀_le_of_re_mem_Icc (HurwitzZeta.hurwitzOddFEPair a)
      (σ₁ := 0) (σ₂ := 3 / 2) (by norm_num)
  refine ⟨M / 2, by positivity, fun s hs1 hs2 => ?_⟩
  rw [HurwitzZeta.completedHurwitzZetaOdd, WeakFEPair.Λ,
    HurwitzZeta.hurwitzOddFEPair_f₀, HurwitzZeta.hurwitzOddFEPair_g₀,
    smul_zero, smul_zero, sub_zero, sub_zero, norm_div, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right (hM ((s + 1) / 2) ?_ ?_) (by norm_num)
  · simp; linarith
  · simp; linarith

lemma completedLFunction_bounded_on_strip {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖completedLFunction χ s‖ ≤ M := by
  have hN1 : N ≠ 1 := fun h => hχ (by subst h; exact Subsingleton.elim _ _)
  have hχ0 : χ 0 = 0 := χ.map_zero' hN1
  have hχsum : ∑ j : ZMod N, χ j = 0 := χ.sum_eq_zero_of_ne_one hχ
  have heq : ∀ s : ℂ, completedLFunction χ s = ZMod.completedLFunction₀ χ s := by
    intro s
    rw [completedLFunction, ZMod.completedLFunction_eq, hχ0, hχsum]
    simp
  choose Me hMe0 hMe using fun j : ZMod N =>
    completedHurwitzZetaEven₀_bounded_on_strip (ZMod.toAddCircle j)
  choose Mo hMo0 hMo using fun j : ZMod N =>
    completedHurwitzZetaOdd_bounded_on_strip (ZMod.toAddCircle j)
  refine ⟨(N : ℝ) * (∑ j : ZMod N, Me j + ∑ j : ZMod N, Mo j), by
      have h1 : 0 ≤ ∑ j : ZMod N, Me j := Finset.sum_nonneg fun j _ => hMe0 j
      have h2 : 0 ≤ ∑ j : ZMod N, Mo j := Finset.sum_nonneg fun j _ => hMo0 j
      positivity, fun s hs1 hs2 => ?_⟩
  rw [heq s, ZMod.completedLFunction₀]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
  have hNpow : ‖(N : ℂ) ^ (-s)‖ ≤ (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp only [neg_re]
    calc (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hχle : ∀ j : ZMod N, ‖χ j‖ ≤ 1 := fun j => χ.norm_le_one j
  have hS1 : ‖∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
      ≤ ∑ j : ZMod N, Me j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    calc ‖χ j‖ * ‖HurwitzZeta.completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖
        ≤ 1 * Me j := mul_le_mul (hχle j) (hMe j s hs1 hs2) (norm_nonneg _) zero_le_one
      _ = Me j := one_mul _
  have hS2 : ‖∑ j : ZMod N, χ j * HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖
      ≤ ∑ j : ZMod N, Mo j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    calc ‖χ j‖ * ‖HurwitzZeta.completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖
        ≤ 1 * Mo j := mul_le_mul (hχle j) (hMo j s hs1 hs2) (norm_nonneg _) zero_le_one
      _ = Mo j := one_mul _
  calc ‖(N : ℂ) ^ (-s) * _ + (N : ℂ) ^ (-s) * _‖
      ≤ ‖(N : ℂ) ^ (-s) * _‖ + ‖(N : ℂ) ^ (-s) * _‖ := norm_add_le _ _
    _ = ‖(N : ℂ) ^ (-s)‖ * _ + ‖(N : ℂ) ^ (-s)‖ * _ := by rw [norm_mul, norm_mul]
    _ ≤ (N : ℝ) * (∑ j : ZMod N, Me j) + (N : ℝ) * (∑ j : ZMod N, Mo j) :=
        add_le_add
          (mul_le_mul hNpow hS1 (norm_nonneg _) hNpos.le)
          (mul_le_mul hNpow hS2 (norm_nonneg _) hNpos.le)
    _ = (N : ℝ) * (∑ j : ZMod N, Me j + ∑ j : ZMod N, Mo j) := by ring

/-! ### 2. Right half-plane bound (`2 ≤ Re(s)`) and order-at-most-1 growth -/

lemma gammaFactor_ne_zero_of_pos_re {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hχ.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

lemma completedLFunction_eq_mul_gammaFactor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 0 < s.re) :
    completedLFunction χ s = LFunction χ s * gammaFactor χ s := by
  have hne : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inl hne)]
  exact (div_mul_cancel₀ _ (gammaFactor_ne_zero_of_pos_re χ hs)).symm

lemma norm_LFunction_le_of_two_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 2 ≤ s.re) :
    ‖LFunction χ s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [LFunction_eq_LSeries χ hs1, LSeries]
  have hsum_nat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hle : ‖∑' n : ℕ, LSeries.term (fun n => χ n) s n‖ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    refine (norm_tsum_le_tsum_norm (χ.LSeriesSummable_of_one_lt_re hs1).norm).trans ?_
    refine Summable.tsum_le_tsum (fun n => ?_) (χ.LSeriesSummable_of_one_lt_re hs1).norm hsum_nat
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.norm_term_eq, ite_eq_right hn]
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hn1 hs
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) by norm_cast] at hpow
      exact div_le_div₀ zero_le_one (χ.norm_le_one n) (by positivity) hpow
  refine hle.trans ?_
  have hpi : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
    exact hasSum_zeta_two.tsum_eq
  rw [hpi]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

private lemma norm_gammaFactor_le_exp_of_two_le_re {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖gammaFactor χ s‖ ≤ Real.exp (C * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨C, hC0, hC⟩ := Complex.Gammaℝ.Stirling.bound_re_ge_zero
  refine ⟨C, hC0, fun s hs => ?_⟩
  have hns : 1 ≤ ‖s‖ := le_trans (by norm_num : (1 : ℝ) ≤ 2) (hs.trans (Complex.re_le_norm s))
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    refine (hC s (by linarith) hns).trans (Real.exp_le_exp.mpr ?_)
    have hlog : Real.log (1 + ‖s‖) ≤ Real.log (2 + ‖s‖) :=
      Real.log_le_log (by linarith [norm_nonneg s]) (by linarith)
    have hlog0 : 0 ≤ Real.log (2 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC0.le) hlog
      (Real.log_nonneg (by linarith)) (by positivity)
  · rw [hχ.gammaFactor_def]
    have hns1 : 1 ≤ ‖s + 1‖ := by
      have : 3 ≤ (s + 1).re := by simp; linarith
      exact le_trans (by norm_num) (this.trans (Complex.re_le_norm _))
    have hle1 : ‖s + 1‖ ≤ 1 + ‖s‖ := by
      calc ‖s + 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 1 + ‖s‖ := by rw [norm_one]; ring
    refine (hC (s + 1) (by simp; linarith) hns1).trans (Real.exp_le_exp.mpr ?_)
    have hlog : Real.log (1 + ‖s + 1‖) ≤ Real.log (2 + ‖s‖) :=
      Real.log_le_log (by linarith [norm_nonneg (s + 1)]) (by linarith)
    have hlog0 : 0 ≤ Real.log (2 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
    exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 hC0.le) hlog
      (Real.log_nonneg (by linarith [norm_nonneg (s + 1)])) (by positivity)

private lemma log_two_add_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 ≤ r → Real.log (2 + r) ≤ K * (1 + r) ^ ε := by
  refine ⟨1 + 1 / ε, by positivity, fun r hr => ?_⟩
  have hp : 0 < 1 + r := by linarith
  have h1 : 1 ≤ (1 + r) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hpow := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp ε)
  rw [Real.log_rpow hp] at hpow
  have hle : Real.log (1 + r) ≤ (1 + r) ^ ε / ε := (le_div_iff₀ hε).2 (by linarith)
  calc Real.log (2 + r) ≤ Real.log (2 * (1 + r)) := Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + Real.log (1 + r) := Real.log_mul (by norm_num) hp.ne'
    _ ≤ (1 + r) ^ ε + (1 + r) ^ ε / ε := add_le_add
          (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) hle
    _ = (1 + 1 / ε) * (1 + r) ^ ε := by ring

/-- For any primitive non-principal Dirichlet character `χ`, `completedLFunction χ` is entire of
order at most `1`. -/
theorem completedLFunction_entireOfOrderAtMost_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Complex.Hadamard.EntireOfOrderAtMost (1 : ℝ) (completedLFunction χ) := by
  obtain ⟨Mstrip, hMstrip0, hMstrip⟩ := completedLFunction_bounded_on_strip hne
  obtain ⟨C1, hC1, hG1⟩ := norm_gammaFactor_le_exp_of_two_le_re χ
  obtain ⟨C2, hC2, hG2⟩ := norm_gammaFactor_le_exp_of_two_le_re χ⁻¹
  refine ⟨differentiable_completedLFunction hne, fun ε hε => ?_⟩
  obtain ⟨K, hK0, hK⟩ := log_two_add_le_rpow hε
  set Cmax : ℝ := max C1 C2 with hCmax_def
  have hCmax0 : 0 < Cmax := lt_of_lt_of_le hC1 (le_max_left _ _)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  set D : ℝ := Cmax * K * (2 * (2 : ℝ) ^ ε) + 2 with hD_def
  have hD0 : 0 < D := by positivity
  set B : ℝ := D + Real.log (Mstrip + 2) + Real.log (‖rootNumber χ‖ + 2) + 2 * Real.log (N : ℝ) + 2
    with hB_def
  have hlogM : 0 ≤ Real.log (Mstrip + 2) := Real.log_nonneg (by linarith)
  have hlogR : 0 ≤ Real.log (‖rootNumber χ‖ + 2) :=
    Real.log_nonneg (by linarith [norm_nonneg (rootNumber χ)])
  have hBpos : 0 < B := by linarith
  refine ⟨B, hBpos, fun s => ?_⟩
  set R : ℝ := 1 + ‖s‖ with hR_def
  have hR1 : 1 ≤ R := by linarith [norm_nonneg s]
  have hRpow : 1 ≤ R ^ (1 + ε) := Real.one_le_rpow hR1 (by linarith)
  have hR_le_pow : R ≤ R ^ (1 + ε) := by
    calc R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
      _ ≤ R ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hRmul : R * R ^ ε = R ^ (1 + ε) := by
    rw [Real.rpow_add (show 0 < R by linarith), Real.rpow_one]
  have hright : ∀ (ψ : DirichletCharacter ℂ N) (Cψ : ℝ), 0 ≤ Cψ → Cψ ≤ Cmax →
      (∀ w : ℂ, 2 ≤ w.re → ‖gammaFactor ψ w‖ ≤ Real.exp (Cψ * (1 + ‖w‖) * Real.log (2 + ‖w‖))) →
      ∀ w : ℂ, 2 ≤ w.re → 1 + ‖w‖ ≤ 2 * R →
        ‖completedLFunction ψ w‖ ≤ Real.exp (D * R ^ (1 + ε)) := by
    intro ψ Cψ hCψ0 hCψ hGψ w hw hRw
    rw [completedLFunction_eq_mul_gammaFactor ψ (by linarith), norm_mul]
    have hL := norm_LFunction_le_of_two_le_re ψ hw
    have hG := hGψ w hw
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hlogw : Real.log (2 + ‖w‖) ≤ K * ((2 : ℝ) ^ ε * R ^ ε) := by
      calc Real.log (2 + ‖w‖) ≤ K * (1 + ‖w‖) ^ ε := hK ‖w‖ (norm_nonneg w)
        _ ≤ K * (2 * R) ^ ε := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith [norm_nonneg w]) hRw hε.le) hK0.le
        _ = K * ((2 : ℝ) ^ ε * R ^ ε) := by rw [Real.mul_rpow (by norm_num) (by linarith)]
    have hlogw0 : 0 ≤ Real.log (2 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
    have hexp_le : Cψ * (1 + ‖w‖) * Real.log (2 + ‖w‖) ≤ Cmax * K * (2 * (2 : ℝ) ^ ε) * R ^ (1 + ε) := by
      calc Cψ * (1 + ‖w‖) * Real.log (2 + ‖w‖)
          ≤ Cmax * (2 * R) * (K * ((2 : ℝ) ^ ε * R ^ ε)) := by
            refine mul_le_mul ?_ hlogw hlogw0 (by positivity)
            exact mul_le_mul hCψ hRw (by linarith [norm_nonneg w]) hCmax0.le
        _ = Cmax * K * (2 * (2 : ℝ) ^ ε) * (R * R ^ ε) := by ring
        _ = Cmax * K * (2 * (2 : ℝ) ^ ε) * R ^ (1 + ε) := by rw [hRmul]
    calc ‖LFunction ψ w‖ * ‖gammaFactor ψ w‖
        ≤ 2 * Real.exp (Cψ * (1 + ‖w‖) * Real.log (2 + ‖w‖)) :=
          mul_le_mul hL hG (norm_nonneg _) (by norm_num)
      _ ≤ Real.exp 2 * Real.exp (Cmax * K * (2 * (2 : ℝ) ^ ε) * R ^ (1 + ε)) :=
          mul_le_mul h2 (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 + Cmax * K * (2 * (2 : ℝ) ^ ε) * R ^ (1 + ε)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (D * R ^ (1 + ε)) := by
          apply Real.exp_le_exp.mpr
          rw [hD_def]
          nlinarith
  rcases le_or_gt 2 s.re with hs2 | hs2
  · refine (hright χ C1 hC1.le (le_max_left _ _) hG1 s hs2 (by linarith)).trans ?_
    apply Real.exp_le_exp.mpr
    have hDB : D ≤ B := by linarith
    exact mul_le_mul_of_nonneg_right hDB (by positivity)
  · rcases le_or_gt (-1) s.re with hs1 | hs1
    · have hst := hMstrip s hs1 hs2.le
      calc ‖completedLFunction χ s‖ ≤ Mstrip := hst
        _ ≤ Mstrip + 2 := by linarith
        _ = Real.exp (Real.log (Mstrip + 2)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (B * R ^ (1 + ε)) := by
            apply Real.exp_le_exp.mpr
            have hle : Real.log (Mstrip + 2) ≤ B := by linarith
            nlinarith
    · -- `s.re < -1`, so `(1 - s).re > 2`: apply functional equation `completedLFunction_one_sub`
      have hfe := hχ.completedLFunction_one_sub (1 - s)
      rw [sub_sub_cancel] at hfe
      rw [hfe, norm_mul, norm_mul]
      have hw_re : 2 ≤ (1 - s).re := by simp; linarith
      have hw_norm : 1 + ‖1 - s‖ ≤ 2 * R := by
        have h1 : ‖1 - s‖ ≤ 1 + ‖s‖ := by
          calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
            _ = 1 + ‖s‖ := by rw [norm_one]
        linarith
      have hright_w := hright χ⁻¹ C2 hC2.le (le_max_right _ _) hG2 (1 - s) hw_re hw_norm
      have hNpow : ‖(N : ℂ) ^ (1 - s - 1 / 2)‖ ≤ Real.exp (2 * Real.log (N : ℝ) * R ^ (1 + ε)) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos,
          Real.rpow_def_of_pos hNpos]
        apply Real.exp_le_exp.mpr
        have hre : (1 - s - 1 / 2).re = 1 / 2 - s.re := by simp; ring
        have hle_re : 1 / 2 - s.re ≤ 2 * R := by
          have : -s.re ≤ ‖s‖ := by
            have := neg_le_abs s.re
            exact this.trans (Complex.abs_re_le_norm s)
          linarith
        rw [hre]
        calc Real.log (N : ℝ) * (1 / 2 - s.re)
            ≤ Real.log (N : ℝ) * (2 * R) := mul_le_mul_of_nonneg_left hle_re hlogN
          _ ≤ Real.log (N : ℝ) * (2 * R ^ (1 + ε)) :=
              mul_le_mul_of_nonneg_left (by linarith) hlogN
          _ = 2 * Real.log (N : ℝ) * R ^ (1 + ε) := by ring
      have hroot : ‖rootNumber χ‖ ≤ Real.exp (Real.log (‖rootNumber χ‖ + 2) * R ^ (1 + ε)) := by
        calc ‖rootNumber χ‖ ≤ ‖rootNumber χ‖ + 2 := by linarith
          _ = Real.exp (Real.log (‖rootNumber χ‖ + 2)) :=
              (Real.exp_log (by linarith [norm_nonneg (rootNumber χ)])).symm
          _ ≤ Real.exp (Real.log (‖rootNumber χ‖ + 2) * R ^ (1 + ε)) := by
              apply Real.exp_le_exp.mpr; nlinarith
      calc ‖(N : ℂ) ^ (1 - s - 1 / 2)‖ * ‖rootNumber χ‖ * ‖completedLFunction χ⁻¹ (1 - s)‖
          ≤ Real.exp (2 * Real.log (N : ℝ) * R ^ (1 + ε)) *
              Real.exp (Real.log (‖rootNumber χ‖ + 2) * R ^ (1 + ε)) *
              Real.exp (D * R ^ (1 + ε)) := by
            refine mul_le_mul ?_ hright_w (norm_nonneg _) (by positivity)
            exact mul_le_mul hNpow hroot (norm_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp ((2 * Real.log (N : ℝ) + Real.log (‖rootNumber χ‖ + 2) + D) * R ^ (1 + ε)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (B * R ^ (1 + ε)) := by
            apply Real.exp_le_exp.mpr
            have : 2 * Real.log (N : ℝ) + Real.log (‖rootNumber χ‖ + 2) + D ≤ B := by linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)

/-! ### 3. Critical strip and nonvanishing at `s = 0` -/

lemma completedLFunction_ne_zero_of_one_le_re {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    completedLFunction χ s ≠ 0 := by
  rw [completedLFunction_eq_mul_gammaFactor χ (by linarith)]
  exact mul_ne_zero (LFunction_ne_zero_of_one_le_re χ (Or.inl hne) hs)
    (gammaFactor_ne_zero_of_pos_re χ (by linarith))

lemma rootNumber_ne_zero_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    rootNumber χ ≠ 0 := by
  have hχ' : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have h1 := hχ.completedLFunction_one_sub (-1 : ℂ)
  have h2 := hχ'.completedLFunction_one_sub (2 : ℂ)
  rw [show (1 : ℂ) - (-1) = 2 by norm_num] at h1
  rw [show (1 : ℂ) - 2 = -1 by norm_num, inv_inv] at h2
  rw [h2] at h1
  have h2ne : completedLFunction χ 2 ≠ 0 :=
    completedLFunction_ne_zero_of_one_le_re hne (by norm_num)
  intro hroot
  rw [hroot, mul_zero, zero_mul] at h1
  exact h2ne h1

lemma completedLFunction_ne_zero_of_re_le_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs : s.re ≤ 0) :
    completedLFunction χ s ≠ 0 := by
  have hne' : χ⁻¹ ≠ 1 := fun h => hne (by simpa using congrArg Inv.inv h)
  have hfe := hχ.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hfe
  rw [hfe]
  have hNne : (N : ℂ) ^ (1 - s - 1 / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => NeZero.ne N (by exact_mod_cast h.1)
  exact mul_ne_zero (mul_ne_zero hNne (rootNumber_ne_zero_of_isPrimitive hχ hne))
    (completedLFunction_ne_zero_of_one_le_re hne' (by simp; linarith))

lemma completedLFunction_zero_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    completedLFunction χ 0 ≠ 0 :=
  completedLFunction_ne_zero_of_re_le_zero hχ hne (by norm_num)

lemma completedLFunction_zero_re_mem {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {ρ : ℂ} (hρ : completedLFunction χ ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra h; push Not at h
    exact completedLFunction_ne_zero_of_re_le_zero hχ hne h hρ
  · by_contra h; push Not at h
    exact completedLFunction_ne_zero_of_one_le_re hne h hρ

lemma LFunction_eq_zero_of_completedLFunction_eq_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {ρ : ℂ}
    (hρ : completedLFunction χ ρ = 0) :
    LFunction χ ρ = 0 := by
  have hpos := (completedLFunction_zero_re_mem hχ hne hρ).1
  have hne0 : ρ ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  rw [LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hne0), hρ, zero_div]

/-! ### 4. Hadamard partial-fraction expansion and zero-sum convergence -/

section Hadamard

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

open Complex.Hadamard in
private lemma toNat_divisor_completedL (hne : χ ≠ 1) (z : ℂ) :
    Int.toNat (MeromorphicOn.divisor (completedLFunction χ) (Set.univ : Set ℂ) z) =
      analyticOrderNatAt (completedLFunction χ) z := by
  simp [divisor_univ_eq_analyticOrderNatAt_int (differentiable_completedLFunction hne) z]

open Complex.Hadamard in
private noncomputable def completedLZeroEquiv (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    divisorZeroIndex₀ (completedLFunction χ) (Set.univ : Set ℂ) ≃
      Σ ρ : {ρ : ℂ // completedLFunction χ ρ = 0}, Fin (analyticOrderNatAt (completedLFunction χ) ρ) where
  toFun p :=
    ⟨⟨p.1.1, by
        have q : Fin (analyticOrderNatAt (completedLFunction χ) p.1.1) :=
          Fin.cast (toNat_divisor_completedL hne p.1.1) p.1.2
        exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.ne_of_gt q.pos)⟩,
      Fin.cast (toNat_divisor_completedL hne p.1.1) p.1.2⟩
  invFun x :=
    ⟨⟨x.1.1, Fin.cast (toNat_divisor_completedL hne x.1.1).symm x.2⟩, by
      intro h0
      change x.1.1 = 0 at h0
      exact completedLFunction_zero_ne_zero hχ hne ((congrArg (completedLFunction χ) h0).symm.trans x.1.2)⟩
  left_inv := by rintro ⟨⟨z, q⟩, hz⟩; rfl
  right_inv := by rintro ⟨⟨z, hz⟩, q⟩; rfl

open Complex.Hadamard in
private lemma completedLZeroEquiv_symm_val (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (x : Σ ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
      Fin (analyticOrderNatAt (completedLFunction χ) ρ)) :
    divisorZeroIndex₀_val ((completedLZeroEquiv hχ hne).symm x) = x.1.1 := rfl

/-- `∑_ρ m_ρ / ‖ρ‖^τ` converges for every `τ > 1`. -/
theorem summable_completedLFunction_zeros_rpow (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {τ : ℝ} (hτ : 1 < τ) :
    Summable fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
      (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ τ := by
  have hord := completedLFunction_entireOfOrderAtMost_one hχ hne
  have hgrowth := hord.exists_log_growth (τ := (1 + τ) / 2) (by linarith) (by linarith)
  have hnt : ∃ s : ℂ, completedLFunction χ s ≠ 0 := ⟨0, completedLFunction_zero_ne_zero hχ hne⟩
  have h1 := Complex.Hadamard.summable_norm_inv_rpow_divisorZeroIndex₀_of_growth
    (f := completedLFunction χ) (ρ := (1 + τ) / 2) (τ := τ) (by linarith) (by linarith)
    (differentiable_completedLFunction hne) hnt hgrowth
  have h2 := ((completedLZeroEquiv hχ hne).symm.summable_iff).2 h1
  have h3 := h2.sigma
  refine h3.congr fun ρ => ?_
  simp only [Function.comp_apply, completedLZeroEquiv_symm_val, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.inv_rpow (norm_nonneg _), div_eq_mul_inv]

/-- `logDeriv Λ(χ, s) - logDeriv Λ(χ, 0) = ∑' ρ, m_ρ (1 / (s - ρ) + 1 / ρ)` whenever `Λ(χ, s) ≠ 0`. -/
theorem hasSum_logDeriv_completedLFunction (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {s : ℂ} (hs : completedLFunction χ s ≠ 0) :
    HasSum (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (s - ρ) + 1 / ρ))
      (logDeriv (completedLFunction χ) s - logDeriv (completedLFunction χ) 0) := by
  have hord := completedLFunction_entireOfOrderAtMost_one hχ hne
  have hnt : ∃ w : ℂ, completedLFunction χ w ≠ 0 := ⟨0, completedLFunction_zero_ne_zero hχ hne⟩
  have hord0 : analyticOrderNatAt (completedLFunction χ) 0 = 0 := by
    by_contra h
    exact completedLFunction_zero_ne_zero hχ hne (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
  obtain ⟨P, hdeg, hfac⟩ :=
    Complex.Hadamard.hadamard_factorization_of_order (ρ := (1 : ℝ)) (by norm_num) hnt hord
  have hfac' : ∀ w : ℂ, completedLFunction χ w =
      Complex.exp (Polynomial.eval w P) *
        Complex.Hadamard.divisorCanonicalProduct 1 (completedLFunction χ) (Set.univ : Set ℂ) w := by
    intro w
    simpa [hord0, Nat.floor_one] using hfac w
  have hsum2 : Summable (fun p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ)
      (Set.univ : Set ℂ) => ‖Complex.Hadamard.divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)) := by
    simpa using hord.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hnt
  have hlogderiv : ∀ z : ℂ, completedLFunction χ z ≠ 0 →
      logDeriv (completedLFunction χ) z =
        Polynomial.eval z P.derivative +
          ∑' p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ) (Set.univ : Set ℂ),
            (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
              1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
    intro z hz_ne
    have hz : ∀ p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ) (Set.univ : Set ℂ),
        z ≠ Complex.Hadamard.divisorZeroIndex₀_val p := by
      intro p hEq
      exact hz_ne (hEq ▸ ((completedLZeroEquiv hχ hne) p).1.2)
    let G : ℂ → ℂ :=
      Complex.Hadamard.divisorCanonicalProduct 1 (completedLFunction χ) (Set.univ : Set ℂ)
    have hfun : completedLFunction χ = fun w : ℂ => Complex.exp (Polynomial.eval w P) * G w :=
      funext hfac'
    have hdiff_exp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z :=
      ((Complex.hasDerivAt_exp (Polynomial.eval z P)).comp z (P.hasDerivAt z)).differentiableAt
    have hprod_ne : G z ≠ 0 :=
      Complex.Hadamard.divisorCanonicalProduct_ne_zero_of_forall_ne 1 (completedLFunction χ) hsum2 hz
    have hdiff_G : DifferentiableAt ℂ G z :=
      Complex.Hadamard.differentiableAt_divisorCanonicalProduct_univ 1 (completedLFunction χ) hsum2 z
    calc logDeriv (completedLFunction χ) z
        = logDeriv (fun w => Complex.exp (Polynomial.eval w P) * G w) z := by rw [hfun]
      _ = logDeriv (fun w => Complex.exp (Polynomial.eval w P)) z + logDeriv G z :=
          logDeriv_mul z (Complex.exp_ne_zero _) hprod_ne hdiff_exp hdiff_G
      _ = Polynomial.eval z P.derivative +
          ∑' p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ) (Set.univ : Set ℂ),
            (1 / (z - Complex.Hadamard.divisorZeroIndex₀_val p) +
              1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
          rw [Polynomial.logDeriv_exp_eval,
            Complex.Hadamard.logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne hsum2 hz]
  have es := hlogderiv s hs
  have e0 := hlogderiv 0 (completedLFunction_zero_ne_zero hχ hne)
  have hz0 : (∑' p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ) (Set.univ : Set ℂ),
      (1 / ((0 : ℂ) - Complex.Hadamard.divisorZeroIndex₀_val p) +
        1 / Complex.Hadamard.divisorZeroIndex₀_val p)) = 0 := by
    have hterm : ∀ p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ) (Set.univ : Set ℂ),
        1 / ((0 : ℂ) - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p = 0 := fun p => by
      rw [zero_sub, one_div, one_div, inv_neg, neg_add_cancel]
    simp only [hterm, tsum_zero]
  have hP : Polynomial.eval s P.derivative = Polynomial.eval 0 P.derivative := by
    have hdeg' : P.degree ≤ 1 := by simpa [Nat.floor_one] using hdeg
    rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg']
    simp
  have hdiff : logDeriv (completedLFunction χ) s - logDeriv (completedLFunction χ) 0 =
      ∑' p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ) (Set.univ : Set ℂ),
        (1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p) := by
    rw [es, e0, hz0, add_zero, hP, add_sub_cancel_left]
  have hs_ne : ∀ p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ) (Set.univ : Set ℂ),
      s ≠ Complex.Hadamard.divisorZeroIndex₀_val p := by
    intro p hEq
    exact hs (hEq ▸ ((completedLZeroEquiv hχ hne) p).1.2)
  have hsum_idx : Summable (fun p : Complex.Hadamard.divisorZeroIndex₀ (completedLFunction χ)
      (Set.univ : Set ℂ) =>
        1 / (s - Complex.Hadamard.divisorZeroIndex₀_val p) +
          1 / Complex.Hadamard.divisorZeroIndex₀_val p) :=
    Complex.Hadamard.summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum2 hs_ne
  have hS : HasSum (fun x : Σ ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
        Fin (analyticOrderNatAt (completedLFunction χ) ρ) =>
      1 / (s - x.1.1) + 1 / x.1.1)
      (logDeriv (completedLFunction χ) s - logDeriv (completedLFunction χ) 0) := by
    rw [hdiff]
    simpa only [Function.comp_def, completedLZeroEquiv_symm_val] using
      ((completedLZeroEquiv hχ hne).symm.hasSum_iff).2 hsum_idx.hasSum
  have hS' := hS.sigma fun ρ => hasSum_fintype _
  refine hS'.congr_fun fun ρ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Hadamard

end GRHLeastPrimeAP
