/-
Copyright 2026 Magicalliuning.
Portions adapted from SchoenfeldRH.Explicit.Formula and SchoenfeldRH.Xi.Basic,
copyright 2026 Andrew V. Sutherland. Modified for Dirichlet L-functions.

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
import GRHLeastPrimeAP.DirichletZeroSum
import SchoenfeldRH.Explicit.Formula
import SchoenfeldRH.ZeroSum.Basic

import GRHLeastPrimeAP.PerronSquare
import GRHLeastPrimeAP.Principal

/-!
# Smoothed explicit formula for a primitive nonprincipal character
The contour integration follows the zeta-case argument of
Andrew V. Sutherland's SchoenfeldRH.Explicit.Formula, adapted to both
parities of a Dirichlet character.
-/

open scoped Topology Classical
open Complex MeasureTheory Set Filter Real ArithmeticFunction DirichletCharacter
open SchoenfeldRH.Explicit

namespace GRHLeastPrimeAP

/-! ### 1. Helper lemmas for trivial-zero series (even and odd characters) -/

private noncomputable def trivZeroOdd (k : ℕ) : ℂ := -(2 * (k : ℂ) + 1)

private lemma trivZeroOdd_re (k : ℕ) : (trivZeroOdd k).re = -(2 * (k : ℝ) + 1) := by
  simp [trivZeroOdd]

private lemma trivZeroOdd_ne_zero (k : ℕ) : trivZeroOdd k ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [trivZeroOdd_re] at this
  simp at this
  linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]

private lemma trivZeroOdd_add_half_ne_zero (k : ℕ) : trivZeroOdd k + (1 / 2 : ℝ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [trivZeroOdd] at this
  linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]

private lemma trivZero_add_half_ne_zero (k : ℕ) : trivZero k + (1 / 2 : ℝ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [trivZero] at this
  linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]

private lemma norm_trivZeroOdd (k : ℕ) : ‖trivZeroOdd k‖ = 2 * (k : ℝ) + 1 := by
  have : trivZeroOdd k = ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) := by simp [trivZeroOdd]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]

private lemma summable_odd_shift_const :
    Summable fun k : ℕ => (1 / (2 * (k : ℂ) + 2) - 1 / (2 * (k : ℂ) + 1)) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
    SchoenfeldRH.P4.summable_base
  refine Summable.of_norm_bounded hbase fun k => ?_
  have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
  have h2 : (2 * (k : ℂ) + 2) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
  have heq : 1 / (2 * (k : ℂ) + 2) - 1 / (2 * (k : ℂ) + 1) =
      -(1 : ℂ) / ((2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 1)) := by
    field_simp [h1, h2]; ring
  rw [heq, norm_div, norm_neg, norm_one, norm_mul]
  have hn1 : ‖(2 * (k : ℂ) + 1)‖ = 2 * (k : ℝ) + 1 := by
    rw [show (2 * (k : ℂ) + 1) = (((2 * (k : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hn2 : ‖(2 * (k : ℂ) + 2)‖ = 2 * (k : ℝ) + 2 := by
    rw [show (2 * (k : ℂ) + 2) = (((2 * (k : ℝ) + 2 : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn1, hn2]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)])

private noncomputable def oddShiftConst : ℂ :=
  ∑' k : ℕ, (1 / (2 * (k : ℂ) + 2) - 1 / (2 * (k : ℂ) + 1))

private lemma hasSum_trivZeroOdd {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => 1 / (s - trivZeroOdd k) + 1 / trivZeroOdd k)
      (-(1 / 2 * Complex.digamma ((s + 1) / 2) + Real.eulerMascheroniConstant / 2) + oddShiftConst) := by
  have hw : 1 / 2 < ((s + 1) / 2).re := by simp; linarith
  have hdig := (SchoenfeldRH.P4.hasSum_digamma hw).mul_left (-(1 / 2 : ℂ))
  have hadd := hdig.add summable_odd_shift_const.hasSum
  convert hadd using 1
  · funext k
    have hk1 : (k : ℂ) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
    have hks : (k : ℂ) + (s + 1) / 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
    have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
    have h2k2 : (2 * (k : ℂ) + 2) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
    have hsk : s - trivZeroOdd k ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [trivZeroOdd] at this; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
    have htz := trivZeroOdd_ne_zero k
    have e1 : s - trivZeroOdd k = 2 * ((k : ℂ) + (s + 1) / 2) := by simp [trivZeroOdd] <;> ring
    have e2 : trivZeroOdd k = -(2 * (k : ℂ) + 1) := rfl
    rw [e1, e2]
    field_simp [hk1, hks, h2k1, h2k2]
    ring
  · rw [Complex.digamma_one]; unfold oddShiftConst; ring

/-! ### 3. Twisted tent sum (primitive non-principal Dirichlet character `χ ≠ 1`) -/

set_option maxHeartbeats 2400000 in
/-- Exact Perron formula at a single cutoff `N ≥ 1` with `μ = 1/2` for a primitive non-principal
character `χ` mod `q`. -/
theorem explicit_formula_char_single {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairE N (1 / 2) ρ) ∧
    Summable (fun k : ℕ => pairE N (1 / 2) (if χ.Even then trivZero k else trivZeroOdd k)) ∧
    (∑ n ∈ Finset.Ioo 0 N, χ n * (Λ n : ℂ) * ((1 - ((n : ℝ) / N) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      = (if χ.Even then
          (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2
            - logDeriv (completedLFunction χ) 0 + 2)
            * ((1 - (N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
          - (Real.log N : ℂ)
        else
          (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2
            + oddShiftConst - logDeriv (completedLFunction χ) 0)
            * ((1 - (N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      - ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
          (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairE N (1 / 2) ρ
      - ∑' k : ℕ, pairE N (1 / 2) (if χ.Even then trivZero k else trivZeroOdd k)) := by
  classical
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℝ := 2 with hc_def
  set μ : ℝ := 1 / 2 with hμ_def
  have hc : 0 < c := by norm_num [hc_def]
  have hcμ : 1 < c + μ := by norm_num [hc_def, hμ_def]
  have hcμ0 : 0 < c + μ := by norm_num [hc_def, hμ_def]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨K, hK0, hK⟩ := integral_norm_pairK_le (δ := 1) one_pos
  set M : ℝ := K * (N : ℝ) ^ c * |μ| * (1 + |μ - 1|) ^ (1 / 2 : ℝ) with hM_def
  have hM0 : 0 ≤ M := by positivity
  have hKw : ∀ w : ℂ, w ≠ 0 → w.re ≤ c - 1 →
      Integrable (pairK N c μ w) ∧ ∫ t : ℝ, ‖pairK N c μ w t‖ ≤ M * ‖w‖ ^ (-(3 / 2 : ℝ)) := by
    intro w hw0 hw
    exact hK N c μ hNpos hcμ w hw0 hw
  -- Facts about zeros of completedLFunction χ
  have hρ : ∀ ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
      (ρ : ℂ) ≠ 0 ∧ (ρ : ℂ).re ≤ c - 1 ∧ (ρ : ℂ).re < c ∧ (ρ : ℂ) + μ ≠ 0 := by
    intro ρ
    obtain ⟨h0, h1⟩ := completedLFunction_zero_re_mem hχ hne ρ.2
    refine ⟨fun h => by rw [h] at h0; simp at h0, by linarith, by linarith, fun h => ?_⟩
    have := congrArg Complex.re h; simp [hμ_def] at this; linarith
  -- Trivial zeros (depending on parity of χ)
  let tz : ℕ → ℂ := fun k => if χ.Even then trivZero k else trivZeroOdd k
  have htz : ∀ k : ℕ, tz k ≠ 0 ∧ (tz k).re ≤ c - 1 ∧ (tz k).re < c ∧ tz k + μ ≠ 0 ∧
      ((k : ℝ) + 1) ≤ ‖tz k‖ := by
    intro k
    dsimp [tz]
    split_ifs
    · refine ⟨trivZero_ne_zero k, ?_, ?_, trivZero_add_half_ne_zero k, ?_⟩
      · rw [trivZero_re]; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
      · rw [trivZero_re]; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
      · rw [norm_trivZero]; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
    · refine ⟨trivZeroOdd_ne_zero k, ?_, ?_, trivZeroOdd_add_half_ne_zero k, ?_⟩
      · rw [trivZeroOdd_re]; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
      · rw [trivZeroOdd_re]; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
      · rw [norm_trivZeroOdd]; linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
  have : Countable {ρ : ℂ // completedLFunction χ ρ = 0} := by
    have han : AnalyticOnNhd ℂ (completedLFunction χ) Set.univ :=
      analyticOnNhd_univ_iff_differentiable.mpr (differentiable_completedLFunction hne)
    have hcodd : (completedLFunction χ ⁻¹' {0})ᶜ ∈ Filter.codiscreteWithin (Set.univ : Set ℂ) :=
      han.preimage_zero_mem_codiscrete (completedLFunction_zero_ne_zero hχ hne)
    have hc' : (completedLFunction χ ⁻¹' {0} ∩ Set.univ).Countable :=
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin hcodd)
    rw [Set.inter_univ] at hc'
    exact hc'.to_subtype
  -- Fubini for nontrivial zeros
  have hF1int : ∀ ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
      Integrable (fun t => (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairK N c μ ρ t) :=
    fun ρ => ((hKw ρ (hρ ρ).1 (hρ ρ).2.1).1).const_mul _
  have hF1norm : ∀ ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
      ∫ t, ‖(analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairK N c μ ρ t‖
        = (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) * ∫ t, ‖pairK N c μ ρ t‖ := by
    intro ρ; simp_rw [norm_mul, Complex.norm_natCast]; exact integral_const_mul _ _
  have hsumH := summable_completedLFunction_zeros_rpow hχ hne (τ := 1 + 1 / 2) (by norm_num)
  have hF1sum : Summable fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
      ∫ t, ‖(analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairK N c μ ρ t‖ := by
    refine (hsumH.mul_left M).of_nonneg_of_le
      (fun ρ => integral_nonneg fun t => norm_nonneg _) (fun ρ => ?_)
    rw [hF1norm]
    have h := (hKw ρ (hρ ρ).1 (hρ ρ).2.1).2
    have e : ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) = 1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_num
    rw [e] at h
    calc (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) * ∫ t, ‖pairK N c μ ρ t‖
        ≤ (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) * (M * (1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = M * ((analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) := by ring
  have hS1 := hasSum_integral_of_summable_integral_norm hF1int hF1sum
  have hS1' : HasSum
      (fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairE N μ ρ)
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairK N c μ ρ t) := by
    have := hS1.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext ρ
    rw [integral_const_mul, integral_pairK N c μ hN1 hc hcμ ρ (hρ ρ).2.2.1 (hρ ρ).1 (hρ ρ).2.2.2]
    field_simp
  have hS1i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF1int hF1sum
  -- Fubini for trivial zeros
  have hF2int : ∀ k : ℕ, Integrable (fun t => pairK N c μ (tz k) t) :=
    fun k => (hKw _ (htz k).1 (htz k).2.1).1
  have hsumk : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hF2sum : Summable fun k : ℕ => ∫ t, ‖pairK N c μ (tz k) t‖ := by
    refine (hsumk.mul_left M).of_nonneg_of_le
      (fun k => integral_nonneg fun t => norm_nonneg _) (fun k => ?_)
    refine (hKw _ (htz k).1 (htz k).2.1).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (htz k).2.2.2.2 (by norm_num)
  have hS2 := hasSum_integral_of_summable_integral_norm hF2int hF2sum
  have hS2' : HasSum (fun k : ℕ => pairE N μ (tz k))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' k : ℕ, pairK N c μ (tz k) t) := by
    have := hS2.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext k
    rw [integral_pairK N c μ hN1 hc hcμ _ (htz k).2.2.1 (htz k).1 (htz k).2.2.2.1]
    field_simp
  have hS2i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF2int hF2sum
  refine ⟨hS1'.summable, hS2'.summable, ?_⟩
  -- Pointwise identity on Re(s) = 2
  have hlogderiv_eq : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n => χ n * (Λ n : ℂ)) s =
        logDeriv (gammaFactor χ) s - logDeriv (completedLFunction χ) s := by
    intro s hs
    have hL := χ.LSeries_twist_vonMangoldt_eq hs
    rw [← LFunction_eq_LSeries χ hs, ← deriv_LFunction_eq_deriv_LSeries χ hs] at hL
    change LSeries (fun n => χ n * (Λ n : ℂ)) s = -deriv (LFunction χ) s / LFunction χ s at hL
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : completedLFunction χ =ᶠ[𝓝 s] fun z => LFunction χ z * gammaFactor χ z := by
      filter_upwards [hopen.mem_nhds (by linarith : (0 : ℝ) < s.re)] with z hz
      exact completedLFunction_eq_mul_gammaFactor χ hz
    have hdiffG : DifferentiableAt ℂ (gammaFactor χ) s := by
      rcases χ.even_or_odd with hE | hO
      · have : gammaFactor χ = Complex.Gammaℝ := funext hE.gammaFactor_def
        rw [this]; exact gammaReal_diff (by linarith)
      · have : gammaFactor χ = fun z => Complex.Gammaℝ (z + 1) := funext hO.gammaFactor_def
        rw [this]
        exact (gammaReal_diff (s := s + 1) (by simp; linarith)).comp s
          ((differentiableAt_id).add_const (1 : ℂ))
    have hld : logDeriv (completedLFunction χ) s =
        logDeriv (LFunction χ) s + logDeriv (gammaFactor χ) s := by
      rw [(logDeriv_congr_nhds hev).eq_of_nhds]
      exact logDeriv_mul s
        (LFunction_ne_zero_of_one_le_re χ (Or.inl hne) hs.le)
        (gammaFactor_ne_zero_of_pos_re χ (by linarith))
        (differentiable_LFunction hne s) hdiffG
    rw [hL, neg_div, ← logDeriv_apply, hld]; ring
  -- Apply perron_weighted_mu
  have hsumΛ : Summable fun n : ℕ => ‖χ n * (Λ n : ℂ)‖ / (n : ℝ) ^ c := by
    have hs := (χ.LSeriesSummable_twist_vonMangoldt (s := (c : ℂ)) (by simp; linarith)).norm
    refine hs.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · simp only [LSeries.norm_term_eq, hn, ↓reduceIte, Pi.mul_apply, ofReal_re]
  have hP := perron_weighted_mu (fun n => χ n * (Λ n : ℂ)) c μ hc hcμ hsumΛ N hN
  -- Split by parity of χ
  let Cconst : ℂ := if χ.Even then
      -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2
        - logDeriv (completedLFunction χ) 0 + 2
    else
      -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2
        + oddShiftConst - logDeriv (completedLFunction χ) 0
  have hinv_int := integrable_perron_inv_sq hNpos hc
  simp only [Complex.ofReal_natCast] at hinv_int
  have hpt : ∀ t : ℝ, LSeries (fun n => χ n * (Λ n : ℂ)) ((c : ℂ) + t * I) *
        ((N : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)))
      = (Cconst * Kmu c μ N t
          - (if χ.Even then (N : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) ^ 2 else 0))
        - ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
            (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairK N c μ ρ t
        - ∑' k : ℕ, pairK N c μ (tz k) t := by
    intro t
    set s : ℂ := (c : ℂ) + t * I with hs_def
    have hre : 1 < s.re := by simp [hs_def, hc_def]
    have hs0 : s ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
    have hsm : s + μ ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [hs_def, hc_def, hμ_def] at this; linarith
    have hG : (N : ℂ) ^ s * (1 / s - 1 / (s + μ)) = Kmu c μ N t := by
      simp only [Kmu, hs_def, Complex.ofReal_natCast]
    have hpart := (hasSum_logDeriv_completedLFunction hχ hne
        (completedLFunction_ne_zero_of_one_le_re hne hre.le)).tsum_eq
    rw [hG, hlogderiv_eq s hre, (sub_eq_iff_eq_add'.mp hpart.symm)]
    have hρK : ∀ ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (s - ρ) + 1 / ρ) * Kmu c μ N t
          = (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairK N c μ ρ t := by
      intro ρ; rw [mul_assoc]
      exact congrArg (fun u => (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * u) (pair_mul_kappa (x := (N : ℝ)) hc hcμ0 (hρ ρ).2.2.1 (hρ ρ).1 t)
    have htzK : ∀ k : ℕ, (1 / (s - tz k) + 1 / tz k) * Kmu c μ N t = pairK N c μ (tz k) t :=
      fun k => pair_mul_kappa (x := (N : ℝ)) hc hcμ0 (htz k).2.2.1 (htz k).1 t
    rw [logDeriv_gammaFactor_eq χ (by linarith)]
    by_cases hE : χ.Even
    · simp only [hE, ↓reduceIte, Cconst, tz]
      have htzE := (hasSum_trivZero (s := s) (by linarith)).tsum_eq
      have hdigE : (1 / 2 : ℂ) * Complex.digamma (s / 2) =
          -(Real.eulerMascheroniConstant : ℂ) / 2 - 1 / s
          - ∑' k : ℕ, (1 / (s - trivZero k) + 1 / trivZero k) := by
        linear_combination htzE
      have h1s : -(1 / s) * Kmu c μ N t =
          2 * Kmu c μ N t - (N : ℂ) ^ s / s ^ 2 := by
        rw [← hG]
        have hμval : (μ : ℂ) = 1 / 2 := by norm_num [hμ_def]
        field_simp [hs0, hsm]
        rw [hμval]
        ring
      have hsum_eq : (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma (s / 2) -
            (logDeriv (completedLFunction χ) 0 +
              ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
                (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (s - ρ) + 1 / ρ))) * Kmu c μ N t
          = ((-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2
              - logDeriv (completedLFunction χ) 0) * Kmu c μ N t
            + (-(1 / s) * Kmu c μ N t))
            - (∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
                (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (s - ρ) + 1 / ρ)) * Kmu c μ N t
            - (∑' k : ℕ, (1 / (s - trivZero k) + 1 / trivZero k)) * Kmu c μ N t := by
        rw [hdigE]; ring
      rw [hsum_eq, h1s, ← tsum_mul_right, ← tsum_mul_right]
      simp only [hρK]
      have htzK' : ∀ k : ℕ, (1 / (s - trivZero k) + 1 / trivZero k) * Kmu c μ N t =
          pairK N c μ (trivZero k) t := by simpa [tz, hE] using htzK
      simp only [htzK']
      ring
    · simp only [hE, ↓reduceIte, Cconst, tz]
      have htzO := (hasSum_trivZeroOdd (s := s) hre).tsum_eq
      have hdigO : (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2) =
          -(Real.eulerMascheroniConstant : ℂ) / 2 + oddShiftConst
          - ∑' k : ℕ, (1 / (s - trivZeroOdd k) + 1 / trivZeroOdd k) := by
        linear_combination htzO
      have hsum_eq : (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2) -
            (logDeriv (completedLFunction χ) 0 +
              ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
                (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (s - ρ) + 1 / ρ))) * Kmu c μ N t
          = (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2
              + oddShiftConst - logDeriv (completedLFunction χ) 0) * Kmu c μ N t
            - (∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
                (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * (1 / (s - ρ) + 1 / ρ)) * Kmu c μ N t
            - (∑' k : ℕ, (1 / (s - trivZeroOdd k) + 1 / trivZeroOdd k)) * Kmu c μ N t := by
        rw [hdigO]; ring
      rw [hsum_eq, ← tsum_mul_right, ← tsum_mul_right]
      simp only [hρK]
      have htzK' : ∀ k : ℕ, (1 / (s - trivZeroOdd k) + 1 / trivZeroOdd k) * Kmu c μ N t =
          pairK N c μ (trivZeroOdd k) t := by simpa [tz, hE] using htzK
      simp only [htzK']
      ring
  simp only [hpt] at hP
  have hA : Integrable (fun t => Cconst * Kmu c μ N t) := (integrable_Kmu hc hcμ hNpos).const_mul _
  have hB : Integrable (fun t : ℝ => if χ.Even then (N : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) ^ 2 else 0) := by
    split_ifs
    · exact hinv_int
    · simp
  have hAB : Integrable (fun t => Cconst * Kmu c μ N t -
      if χ.Even then (N : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) ^ 2 else 0) := hA.sub hB
  have hABC : Integrable (fun t => Cconst * Kmu c μ N t -
      (if χ.Even then (N : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) ^ 2 else 0) -
      ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairK N c μ ρ t) := hAB.sub hS1i
  rw [integral_sub hABC hS2i, integral_sub hAB hS1i, integral_sub hA hB,
    integral_const_mul, integral_Kmu _ _ _ hNpos hc hcμ] at hP
  simp only [hN1, ↓reduceIte] at hP
  rw [hP, mul_sub, mul_sub, mul_sub, ← hS1'.tsum_eq, ← hS2'.tsum_eq]
  have hconst_term : (1 / (2 * Real.pi) : ℂ) * (Cconst * (2 * Real.pi *
      ((1 - (N : ℝ) ^ (-μ) : ℝ) : ℂ))) = Cconst * ((1 - (N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hμ_def]; field_simp [hpi]
  rw [hconst_term]
  by_cases hE : χ.Even
  · simp only [hE, ↓reduceIte, Cconst, tz]
    have hlog := perron_inv_sq (y := (N : ℝ)) (c := c) hN1 hc
    simp only [Complex.ofReal_natCast] at hlog
    rw [hlog]
  · simp only [hμ_def, hE, ↓reduceIte, Cconst, tz, integral_zero, mul_zero, sub_zero]

set_option maxHeartbeats 1600000 in
/-- Under `DirichletLZerosOnLine`, for any primitive non-principal character `χ` mod `q` and `m ≥ 1`,
`‖∑_{0 < n < 16m} χ(n) * Λ(n) * tentWeight m n‖ ≤ (24 * log q + 144) * √m + 27`. -/
theorem tentSum_char_bound (hGRH : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖∑ n ∈ Finset.Ioo 0 (16 * m), χ n * (Λ n : ℂ) * (tentWeight m n : ℂ)‖
      ≤ (24 * Real.log (q : ℝ) + 144) * Real.sqrt m + 27 := by
  have h16 : 1 ≤ 16 * m := by omega
  have h4 : 1 ≤ 4 * m := by omega
  have hF16 := explicit_formula_char_single hχ hne (16 * m) h16
  have hF4 := explicit_formula_char_single hχ hne (4 * m) h4
  have hF1 := explicit_formula_char_single hχ hne m hm
  let tz : ℕ → ℂ := fun k => if χ.Even then trivZero k else trivZeroOdd k
  have htsumZ :
      2 * (∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
          (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairE (16 * m : ℕ) (1 / 2) ρ)
      - 3 * (∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
          (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairE (4 * m : ℕ) (1 / 2) ρ)
      + (∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
          (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * pairE m (1 / 2) ρ)
      = ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
          (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * tentPairE m ρ := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hF16.1.mul_left 2).tsum_sub (hF4.1.mul_left 3),
      ← ((hF16.1.mul_left 2).sub (hF4.1.mul_left 3)).tsum_add hF1.1]
    congr 1; funext ρ
    rw [← tentPairE_eq_comb m hm ρ]; ring
  have htsumT :
      2 * (∑' k : ℕ, pairE (16 * m : ℕ) (1 / 2) (tz k))
      - 3 * (∑' k : ℕ, pairE (4 * m : ℕ) (1 / 2) (tz k))
      + (∑' k : ℕ, pairE m (1 / 2) (tz k))
      = ∑' k : ℕ, tentPairE m (tz k) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hF16.2.1.mul_left 2).tsum_sub (hF4.2.1.mul_left 3),
      ← ((hF16.2.1.mul_left 2).sub (hF4.2.1.mul_left 3)).tsum_add hF1.2.1]
    congr 1; funext k
    exact tentPairE_eq_comb m hm (tz k)
  have hlog_comb :
      2 * (Real.log ((16 * m : ℕ) : ℝ) : ℂ)
      - 3 * (Real.log ((4 * m : ℕ) : ℝ) : ℂ)
      + (Real.log (m : ℝ) : ℂ) = 2 * (Real.log 2 : ℂ) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h16l : Real.log ((16 * m : ℕ) : ℝ) = 4 * Real.log 2 + Real.log m := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) hm0.ne',
        show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
    have h4l : Real.log ((4 * m : ℕ) : ℝ) = 2 * Real.log 2 + Real.log m := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) hm0.ne',
        show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h16l, h4l]; push_cast; ring
  have hcc := tent_const_cancel m hm
  have hid : ∑ n ∈ Finset.Ioo 0 (16 * m), χ n * (Λ n : ℂ) * (tentWeight m n : ℂ)
      = (if χ.Even then -(2 * (Real.log 2 : ℂ)) else 0)
        - ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
            (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * tentPairE m ρ
        - ∑' k : ℕ, tentPairE m (tz k) := by
    rw [sum_tentWeight_eq (fun n => χ n * (Λ n : ℂ)) m, hF16.2.2, hF4.2.2, hF1.2.2]
    by_cases hE : χ.Even
    · simp only [hE, ↓reduceIte, tz] at htsumT ⊢
      linear_combination
        (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2
          - logDeriv (completedLFunction χ) 0 + 2) * hcc - hlog_comb - htsumZ - htsumT
    · simp only [hE, ↓reduceIte, tz] at htsumT ⊢
      linear_combination
        (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) - (Real.eulerMascheroniConstant : ℂ) / 2
          + oddShiftConst - logDeriv (completedLFunction χ) 0) * hcc - htsumZ - htsumT
  rw [hid]
  -- Bound the three pieces
  have hE_norm : ‖(if χ.Even then -(2 * (Real.log 2 : ℂ)) else (0 : ℂ))‖ ≤ 2 := by
    split_ifs
    · rw [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.log_pos one_lt_two)]
      linarith [Real.log_two_lt_d9]
    · simp
  have hZ_norm : ‖∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
        (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * tentPairE m ρ‖
      ≤ (24 * Real.log (q : ℝ) + 144) * Real.sqrt m := by
    obtain ⟨hsum2, htsum2⟩ := tsum_completedLFunction_zero_inv_norm_sq_le hGRH hχ hne
    have hdom : Summable fun ρ : {ρ : ℂ // completedLFunction χ ρ = 0} =>
        8 * Real.sqrt m * ((analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) :=
      hsum2.mul_left (8 * Real.sqrt m)
    have hle : ∀ ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
        ‖(analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * tentPairE m ρ‖ ≤
          8 * Real.sqrt m * ((analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
      intro ρ
      rw [norm_mul, Complex.norm_natCast]
      have hstrip := completedLFunction_zero_re_mem hχ hne ρ.2
      have hL0 := LFunction_eq_zero_of_completedLFunction_eq_zero hχ hne ρ.2
      have hre : (ρ : ℂ).re = 1 / 2 := hGRH q χ ρ hstrip.1 hstrip.2 hL0
      have hb := norm_tentPairE_of_re_eq_half hm hre
      calc (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) * ‖tentPairE m ρ‖
          ≤ (analyticOrderNatAt (completedLFunction χ) ρ : ℝ) * (8 * Real.sqrt m / ‖(ρ : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
        _ = 8 * Real.sqrt m * ((analyticOrderNatAt (completedLFunction χ) ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    refine (norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans ?_
    refine (Summable.tsum_le_tsum hle (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hdom).trans ?_
    rw [tsum_mul_left]
    nlinarith [Real.sqrt_nonneg m]
  have hT_norm : ‖∑' k : ℕ, tentPairE m (tz k)‖ ≤ 25 := by
    have hdom : Summable fun k : ℕ => 12 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
      SchoenfeldRH.P4.summable_base.mul_left 12
    have hle : ∀ k : ℕ, ‖tentPairE m (tz k)‖ ≤ 12 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      intro k
      dsimp [tz]
      split_ifs
      · have hk1 : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
        have heq : trivZero k = -(((2 * ((k : ℝ) + 1) : ℝ)) : ℂ) := by simp [trivZero]
        rw [heq]
        refine (norm_tentPairE_neg_nat hm hk1).trans ?_
        have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_left (by norm_num) hpos
          (pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ (k : ℝ) from Nat.cast_nonneg k]) 2)
      · have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
        have heq : trivZeroOdd k = -(((2 * (k : ℝ) + 1 : ℝ)) : ℂ) := by simp [trivZeroOdd] <;> ring
        rw [heq]
        refine (norm_tentPairE_neg_nat hm hk1).trans ?_
        have hden : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    refine (norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans ?_
    refine (Summable.tsum_le_tsum hle (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hdom).trans ?_
    rw [tsum_mul_left]
    linarith [tsum_inv_nat_add_one_sq_le]
  calc ‖(if χ.Even then -(2 * (Real.log 2 : ℂ)) else 0)
        - ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
            (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * tentPairE m ρ
        - ∑' k : ℕ, tentPairE m (tz k)‖
      ≤ ‖(if χ.Even then -(2 * (Real.log 2 : ℂ)) else 0)
          - ∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
              (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * tentPairE m ρ‖
        + ‖∑' k : ℕ, tentPairE m (tz k)‖ := norm_sub_le _ _
    _ ≤ (‖(if χ.Even then -(2 * (Real.log 2 : ℂ)) else 0)‖
          + ‖∑' ρ : {ρ : ℂ // completedLFunction χ ρ = 0},
              (analyticOrderNatAt (completedLFunction χ) ρ : ℂ) * tentPairE m ρ‖)
        + ‖∑' k : ℕ, tentPairE m (tz k)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (2 + (24 * Real.log (q : ℝ) + 144) * Real.sqrt m) + 25 := by linarith
    _ = (24 * Real.log (q : ℝ) + 144) * Real.sqrt m + 27 := by ring

end GRHLeastPrimeAP

#print axioms GRHLeastPrimeAP.explicit_formula_char_single
#print axioms GRHLeastPrimeAP.tentSum_char_bound
