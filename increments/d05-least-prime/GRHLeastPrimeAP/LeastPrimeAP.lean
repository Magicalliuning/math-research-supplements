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

import GRHLeastPrimeAP.DirichletExplicit
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import GRHLeastPrimeAP.RHBridge

/-! # Combining the principal and nonprincipal primitive character estimates -/

open ArithmeticFunction DirichletCharacter Filter
open scoped Classical Asymptotics
namespace GRHLeastPrimeAP

theorem primitiveTentEstimate_of_GRH (hGRH : DirichletLZerosOnLine) : PrimitiveTentEstimate := by
  intro d hd χ hχ m hm
  by_cases h1 : χ = 1
  · subst χ
    have hd1 := (isPrimitive_def _).mp hχ
    rw [conductor_one] at hd1
    subst d
    have hr := tentSum_vonMangoldt_bound (riemannHypothesis_of_dirichletLZerosOnLine hGRH) hm
    have hsum : (∑ n ∈ Finset.Ioo 0 (16 * m),
        (1 : DirichletCharacter ℂ 1) n * (Λ n : ℂ) * (tentWeight m n : ℂ)) =
        ((∑ n ∈ Finset.Ioo 0 (16 * m), (Λ n : ℝ) * tentWeight m n : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subsingleton.elim (n : ZMod 1) (1 : ZMod 1), map_one, one_mul, Complex.ofReal_mul]
    rw [hsum, ite_eq_left rfl, Nat.cast_one, Real.log_one]
    linarith [Real.sqrt_nonneg m]
  · rw [ite_eq_right h1, sub_zero]
    exact tentSum_char_bound hGRH hχ h1 hm

theorem exists_prime_modEq_lt_of_GRH (hGRH : DirichletLZerosOnLine)
    (q a : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ q.totient + 1 < p ∧
      (p : ℝ) < 57648 * ((q.totient : ℝ) * Real.log q) ^ 2 :=
  exists_prime_modEq_of_tent_estimate (primitiveTentEstimate_of_GRH hGRH) q a hq hcop

theorem exists_prime_modEq_le_of_GRH (hGRH : DirichletLZerosOnLine)
    (q a : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧
      (p : ℝ) ≤ 200000 * ((q.totient : ℝ) * Real.log q) ^ 2 := by
  obtain ⟨p, hp, ha, _, hbound⟩ := exists_prime_modEq_lt_of_GRH hGRH q a hq hcop
  exact ⟨p, hp, ha, hbound.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩

theorem leastPrimeIn_lt_of_GRH (hGRH : DirichletLZerosOnLine)
    (q a : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q) :
    (leastPrimeIn q a : ℝ) < 57648 * ((q.totient : ℝ) * Real.log q) ^ 2 := by
  obtain ⟨p, hp, ha, _, hbound⟩ := exists_prime_modEq_lt_of_GRH hGRH q a hq hcop
  have hmin : leastPrimeIn q a ≤ p := Nat.sInf_le ⟨hp, ha⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr hmin) hbound

/-- Explicit upper bound on `leastPrimeIn q a` (`Arxiv.«2404.02329».leastPrimeIn`). -/
theorem leastPrimeIn_le_of_GRH (hGRH : DirichletLZerosOnLine)
    (q a : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q) :
    (leastPrimeIn q a : ℝ) ≤ 200000 * ((q.totient : ℝ) * Real.log q) ^ 2 := by
  obtain ⟨p, hp_prime, hp_mod, hp_le⟩ := exists_prime_modEq_le_of_GRH hGRH q a hq hcop
  have hle : leastPrimeIn q a ≤ p := Nat.sInf_le ⟨hp_prime, hp_mod⟩
  exact (Nat.cast_le.mpr hle).trans hp_le

theorem maxLeastPrime_lt_of_GRH (hGRH : DirichletLZerosOnLine) (q : ℕ) (hq : 2 ≤ q) :
    (maxLeastPrime q : ℝ) < 57648 * ((q.totient : ℝ) * Real.log q) ^ 2 := by
  let S := (Finset.range q).filter (Nat.Coprime q)
  have hs : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_right q⟩⟩
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hs (leastPrimeIn q)
  change ((S.sup (leastPrimeIn q) : ℕ) : ℝ) < _
  rw [hsup]
  exact leastPrimeIn_lt_of_GRH hGRH q a hq (Finset.mem_filter.mp ha).2.symm

/-- The original numerical target as a corollary of the strict bound. -/
theorem maxLeastPrime_le_of_GRH (hGRH : DirichletLZerosOnLine) (q : ℕ) (hq : 2 ≤ q) :
    (maxLeastPrime q : ℝ) ≤ 200000 * ((q.totient : ℝ) * Real.log q) ^ 2 :=
  (maxLeastPrime_lt_of_GRH hGRH q hq).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

/-- Asymptotic form for `Arxiv.«2404.02329».maxLeastPrime`:
`P(n) = O((φ(n) * log n)^2)`. -/
theorem maxLeastPrime_isBigO_of_GRH (hGRH : DirichletLZerosOnLine) :
    (fun n : ℕ => (maxLeastPrime n : ℝ)) =O[atTop]
      (fun n : ℕ => ((n.totient : ℝ) * Real.log n) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 200000 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  exact maxLeastPrime_le_of_GRH hGRH n hn

/-- Strong bound for `Erdos456.p n` (the least prime `≡ 1 [MOD n]`):
`p_n = O((φ(n) * log n)^2)`. -/
theorem erdos456P_isBigO_of_GRH (hGRH : DirichletLZerosOnLine) :
    (fun n : ℕ => (erdos456P n : ℝ)) =O[atTop]
      (fun n : ℕ => ((n.totient : ℝ) * Real.log n) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 200000 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  exact leastPrimeIn_le_of_GRH hGRH n 1 hn (Nat.coprime_one_left n)

/-- Linnik's theorem for `Erdos456.p n` (with explicit exponent `L = 3`, matching
`Erdos456.erdos_456.variants.linniks_theorem` verbatim). -/
theorem erdos456_linniks_theorem_of_GRH (hGRH : DirichletLZerosOnLine) :
    ∃ L : ℝ, (fun n : ℕ => (erdos456P n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ L) := by
  refine ⟨3, ?_⟩
  refine Asymptotics.IsBigO.of_bound 200000 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have h1 := leastPrimeIn_le_of_GRH hGRH n 1 hn (Nat.coprime_one_left n)
  have hφ : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have hlog : Real.log (n : ℝ) ≤ Real.sqrt n := by
    have hn0 : (0 : ℝ) < n := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hn0) two_pos)
    rw [Real.log_div (Real.sqrt_pos.mpr hn0).ne' two_ne_zero, Real.log_sqrt hn0.le] at h
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq : ((n.totient : ℝ) * Real.log n) ^ 2 ≤ (n : ℝ) ^ (3 : ℝ) := by
    have hprod : (n.totient : ℝ) * Real.log n ≤ (n : ℝ) * Real.sqrt n :=
      mul_le_mul hφ hlog hlog_nn (Nat.cast_nonneg n)
    have hsq1 : ((n.totient : ℝ) * Real.log n) ^ 2 ≤ ((n : ℝ) * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod 2
    have hsq2 : ((n : ℝ) * Real.sqrt n) ^ 2 = (n : ℝ) ^ (3 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  change (leastPrimeIn n 1 : ℝ) ≤ 200000 * (n : ℝ) ^ (3 : ℝ)
  nlinarith

end GRHLeastPrimeAP

#print axioms GRHLeastPrimeAP.primitiveTentEstimate_of_GRH
#print axioms GRHLeastPrimeAP.exists_prime_modEq_lt_of_GRH
#print axioms GRHLeastPrimeAP.exists_prime_modEq_le_of_GRH
#print axioms GRHLeastPrimeAP.leastPrimeIn_lt_of_GRH
#print axioms GRHLeastPrimeAP.leastPrimeIn_le_of_GRH
#print axioms GRHLeastPrimeAP.maxLeastPrime_le_of_GRH
#print axioms GRHLeastPrimeAP.maxLeastPrime_isBigO_of_GRH
#print axioms GRHLeastPrimeAP.erdos456P_isBigO_of_GRH
#print axioms GRHLeastPrimeAP.erdos456_linniks_theorem_of_GRH
#print axioms GRHLeastPrimeAP.maxLeastPrime_lt_of_GRH
