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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Portmanteau / interval equidistribution bridge

Converts equidistribution of continuous test functions over a cofinite set of
primes into convergence of empirical frequencies in closed intervals `[a, b]`
over all primes `< N`, for any probability measure on `ℝ` with a continuous CDF.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.Portmanteau

open Filter MeasureTheory Topology
open scoped Classical

/-- Continuous upper bump function supported on `[a - δ, b + δ]` and equal to `1` on `[a, b]`. -/
noncomputable def upperTent (a b δ : ℝ) : C(ℝ, ℝ) where
  toFun x := max 0 (min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)))
  continuous_toFun := by fun_prop

/-- Continuous lower bump function supported on `[a, b]` and equal to `1` on `[a + δ, b - δ]`. -/
noncomputable def lowerTent (a b δ : ℝ) : C(ℝ, ℝ) where
  toFun x := max 0 (min 1 (min ((x - a) / δ) ((b - x) / δ)))
  continuous_toFun := by fun_prop

lemma upperTent_nonneg (a b δ x : ℝ) : 0 ≤ upperTent a b δ x :=
  le_max_left _ _

lemma upperTent_le_one (a b δ x : ℝ) : upperTent a b δ x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma upperTent_eq_one {a b δ x : ℝ} (hδ : 0 < δ) (hx : a ≤ x ∧ x ≤ b) :
    upperTent a b δ x = 1 := by
  have h1 : 1 ≤ (x - (a - δ)) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have h2 : 1 ≤ (b + δ - x) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have hm : min 1 (min ((x - (a - δ)) / δ) ((b + δ - x) / δ)) = 1 :=
    min_eq_left (le_min h1 h2)
  change max 0 _ = 1
  rw [hm]
  norm_num

lemma upperTent_eq_zero {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a - δ ∨ b + δ ≤ x) :
    upperTent a b δ x = 0 := by
  change max 0 (min 1 (min ((x - (a - δ)) / δ) ((b + δ - x) / δ))) = 0
  apply max_eq_left
  refine (min_le_right _ _).trans ?_
  rcases hx with h1 | h2
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

lemma lowerTent_nonneg (a b δ x : ℝ) : 0 ≤ lowerTent a b δ x :=
  le_max_left _ _

lemma lowerTent_le_one (a b δ x : ℝ) : lowerTent a b δ x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma lowerTent_eq_one {a b δ x : ℝ} (hδ : 0 < δ) (hx : a + δ ≤ x ∧ x ≤ b - δ) :
    lowerTent a b δ x = 1 := by
  have h1 : 1 ≤ (x - a) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have h2 : 1 ≤ (b - x) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have hm : min 1 (min ((x - a) / δ) ((b - x) / δ)) = 1 :=
    min_eq_left (le_min h1 h2)
  change max 0 _ = 1
  rw [hm]
  norm_num

lemma lowerTent_eq_zero {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a ∨ b ≤ x) :
    lowerTent a b δ x = 0 := by
  change max 0 (min 1 (min ((x - a) / δ) ((b - x) / δ))) = 0
  apply max_eq_left
  refine (min_le_right _ _).trans ?_
  rcases hx with h1 | h2
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

lemma indicator_le_upperTent {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (Set.Icc a b).indicator (fun _ => (1 : ℝ)) x ≤ upperTent a b δ x := by
  by_cases hx : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hx, upperTent_eq_one hδ hx]
  · rw [Set.indicator_of_notMem hx]; exact upperTent_nonneg a b δ x

lemma upperTent_le_indicator {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    upperTent a b δ x ≤ (Set.Icc (a - δ) (b + δ)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.Icc (a - δ) (b + δ)
  · rw [Set.indicator_of_mem hx]; exact upperTent_le_one a b δ x
  · rw [Set.indicator_of_notMem hx]
    have hnot : x ≤ a - δ ∨ b + δ ≤ x := by
      rw [Set.mem_Icc, not_and_or] at hx
      rcases hx with h | h
      · exact Or.inl (le_of_not_ge h)
      · exact Or.inr (le_of_not_ge h)
    rw [upperTent_eq_zero hδ hnot]

lemma indicator_le_lowerTent {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (Set.Icc (a + δ) (b - δ)).indicator (fun _ => (1 : ℝ)) x ≤ lowerTent a b δ x := by
  by_cases hx : x ∈ Set.Icc (a + δ) (b - δ)
  · rw [Set.indicator_of_mem hx, lowerTent_eq_one hδ hx]
  · rw [Set.indicator_of_notMem hx]; exact lowerTent_nonneg a b δ x

lemma lowerTent_le_indicator {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    lowerTent a b δ x ≤ (Set.Icc a b).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hx]; exact lowerTent_le_one a b δ x
  · rw [Set.indicator_of_notMem hx]
    have hnot : x ≤ a ∨ b ≤ x := by
      rw [Set.mem_Icc, not_and_or] at hx
      rcases hx with h | h
      · exact Or.inl (le_of_not_ge h)
      · exact Or.inr (le_of_not_ge h)
    rw [lowerTent_eq_zero hδ hnot]

lemma tendsto_card_primesBelow :
    Tendsto (fun N : ℕ => ((Nat.primesBelow N).card : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt B
  have hinf : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq K
  refine ⟨S.sup id + 1, fun N hN => ?_⟩
  have hsub : S ⊆ Nat.primesBelow N := by
    intro p hp
    rw [Nat.mem_primesBelow]
    refine ⟨?_, hS_sub hp⟩
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hp) (Nat.lt_of_succ_le hN)
  have hle : K ≤ (Nat.primesBelow N).card := hS_card ▸ Finset.card_le_card hsub
  exact hK.le.trans (by exact_mod_cast hle)

/-- Dropping a finite set of exceptional primes does not change the limiting empirical average
of bounded functions over `Nat.primesBelow N`. -/
lemma tendsto_avg_all_primes_of_cofinite
    {s : Set ℕ} (hs : sᶜ.Finite) {g : ℕ → ℝ} (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    {L : ℝ}
    (hlim : Tendsto (fun N : ℕ =>
        (∑ p ∈ (Nat.primesBelow N).filter (fun p => p ∈ s), g p) /
          (((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ))
      atTop (nhds L)) :
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N, g p) / ((Nat.primesBelow N).card : ℝ))
      atTop (nhds L) := by
  classical
  let B : Finset ℕ := hs.toFinset
  have hcard_tendsto := tendsto_card_primesBelow
  -- Let P(N) = #(primesBelow N), G(N) = #(good primes below N).
  -- We have P(N) - B.card ≤ G(N) ≤ P(N), so G(N) / P(N) → 1.
  have hratio : Tendsto (fun N : ℕ =>
      (((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ) / ((Nat.primesBelow N).card : ℝ))
      atTop (nhds 1) := by
    have hinv : Tendsto (fun N : ℕ => (B.card : ℝ) / ((Nat.primesBelow N).card : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hcard_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hinv)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hcard_tendsto.eventually_gt_atTop 0] with N hP
      have hbad : ((Nat.primesBelow N).filter (fun p => p ∉ s)).card ≤ B.card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter] at hp
        exact hs.mem_toFinset.mpr hp.2
      have hsplit : ((Nat.primesBelow N).filter (fun p => p ∈ s)).card +
          ((Nat.primesBelow N).filter (fun p => p ∉ s)).card = (Nat.primesBelow N).card :=
        Finset.card_filter_add_card_filter_not _
      have hle : ((Nat.primesBelow N).card : ℝ) - (B.card : ℝ) ≤
          (((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ) := by
        have : (Nat.primesBelow N).card ≤
            ((Nat.primesBelow N).filter (fun p => p ∈ s)).card + B.card := by omega
        have hcast : ((Nat.primesBelow N).card : ℝ) ≤
            (((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ) + (B.card : ℝ) := by
          exact_mod_cast this
        linarith
      rw [le_div_iff₀ hP]
      calc (1 - (B.card : ℝ) / ((Nat.primesBelow N).card : ℝ)) * ((Nat.primesBelow N).card : ℝ)
          = ((Nat.primesBelow N).card : ℝ) - (B.card : ℝ) := by field_simp [hP.ne']
        _ ≤ _ := hle
    · filter_upwards [hcard_tendsto.eventually_gt_atTop 0] with N hP
      rw [div_le_one hP]
      exact_mod_cast Finset.card_filter_le _ _
  -- Also the bad-prime sum divided by P(N) tends to 0.
  have hbad_sum : Tendsto (fun N : ℕ =>
      (∑ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ s), g p) / ((Nat.primesBelow N).card : ℝ))
      atTop (nhds 0) := by
    have htop : Tendsto (fun N : ℕ => (B.card : ℝ) / ((Nat.primesBelow N).card : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hcard_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [hcard_tendsto.eventually_gt_atTop 0] with N hP
      exact div_nonneg (Finset.sum_nonneg fun p _ => hg0 p) hP.le
    · filter_upwards [hcard_tendsto.eventually_gt_atTop 0] with N hP
      apply div_le_div_of_nonneg_right _ hP.le
      have hbad : ((Nat.primesBelow N).filter (fun p => p ∉ s)).card ≤ B.card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter] at hp
        exact hs.mem_toFinset.mpr hp.2
      calc ∑ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ s), g p
          ≤ ∑ _p ∈ (Nat.primesBelow N).filter (fun p => p ∉ s), (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => hg1 p
        _ = (((Nat.primesBelow N).filter (fun p => p ∉ s)).card : ℝ) := by simp
        _ ≤ (B.card : ℝ) := by exact_mod_cast hbad
  -- Combine: full avg = good avg * (G/P) + bad sum / P → L * 1 + 0 = L.
  have hcomb : Tendsto (fun N : ℕ =>
      ((∑ p ∈ (Nat.primesBelow N).filter (fun p => p ∈ s), g p) /
          (((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ)) *
        ((((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ) / ((Nat.primesBelow N).card : ℝ)) +
      (∑ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ s), g p) / ((Nat.primesBelow N).card : ℝ))
      atTop (nhds (L * 1 + 0)) :=
    (hlim.mul hratio).add hbad_sum
  rw [mul_one, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hcard_tendsto.eventually_gt_atTop (B.card : ℝ)] with N hP
  have hG_pos : 0 < (((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ) := by
    have hbad : ((Nat.primesBelow N).filter (fun p => p ∉ s)).card ≤ B.card := by
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter] at hp
      exact hs.mem_toFinset.mpr hp.2
    have hsplit : ((Nat.primesBelow N).filter (fun p => p ∈ s)).card +
        ((Nat.primesBelow N).filter (fun p => p ∉ s)).card = (Nat.primesBelow N).card :=
      Finset.card_filter_add_card_filter_not _
    have hbadR : (((Nat.primesBelow N).filter (fun p => p ∉ s)).card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast hbad
    have hsplitR : (((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ) +
        (((Nat.primesBelow N).filter (fun p => p ∉ s)).card : ℝ) = ((Nat.primesBelow N).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hsum : (∑ p ∈ (Nat.primesBelow N).filter (fun p => p ∈ s), g p) +
      (∑ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ s), g p) =
      ∑ p ∈ Nat.primesBelow N, g p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [div_mul_div_cancel₀ hG_pos.ne', ← add_div, hsum]

/-- Main Portmanteau theorem for intervals `[a, b]`: if continuous test functions applied to
`x p` equidistribute over a cofinite set of primes `s` with respect to a probability measure `μ`
on `ℝ` having a continuous CDF `F`, then the empirical frequency of `x p ∈ [a, b]` over all primes
`< N` tends to `F b - F a`. -/
theorem tendsto_interval_freq_of_continuous_equidist
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_icc : ∀ u v : ℝ, u ≤ v → μ.real (Set.Icc u v) = F v - F u)
    {s : Set ℕ} (hs : sᶜ.Finite)
    {x : ℕ → ℝ}
    (hequi : ∀ f : C(ℝ, ℝ), (∀ t, 0 ≤ f t) → (∀ t, f t ≤ 1) →
      Tendsto (fun N : ℕ =>
          (∑ p ∈ (Nat.primesBelow N).filter (fun p => p ∈ s), f (x p)) /
            (((Nat.primesBelow N).filter (fun p => p ∈ s)).card : ℝ))
        atTop (nhds (∫ y, f y ∂μ)))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ =>
        (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ b)).card : ℝ) /
          ((Nat.primesBelow N).card : ℝ))
      atTop (nhds (F b - F a)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Integral bounds for upperTent and lowerTent via `hF_icc`.
  have int_upper (δ : ℝ) (hδ : 0 < δ) :
      ∫ y, upperTent a b δ y ∂μ ≤ F (b + δ) - F (a - δ) := by
    have hint1 : Integrable (upperTent a b δ) μ :=
      Integrable.of_bound (upperTent a b δ).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (upperTent_nonneg a b δ y)]
          exact upperTent_le_one a b δ y)
    have hint2 : Integrable ((Set.Icc (a - δ) (b + δ)).indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    calc ∫ y, upperTent a b δ y ∂μ
        ≤ ∫ y, (Set.Icc (a - δ) (b + δ)).indicator (fun _ => (1 : ℝ)) y ∂μ :=
          integral_mono hint1 hint2 (upperTent_le_indicator hδ)
      _ = μ.real (Set.Icc (a - δ) (b + δ)) := by
          rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]
      _ = F (b + δ) - F (a - δ) := hF_icc (a - δ) (b + δ) (by linarith)
  have int_lower (δ : ℝ) (hδ : 0 < δ) (hδ2 : a + δ ≤ b - δ) :
      F (b - δ) - F (a + δ) ≤ ∫ y, lowerTent a b δ y ∂μ := by
    have hint1 : Integrable ((Set.Icc (a + δ) (b - δ)).indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    have hint2 : Integrable (lowerTent a b δ) μ :=
      Integrable.of_bound (lowerTent a b δ).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (lowerTent_nonneg a b δ y)]
          exact lowerTent_le_one a b δ y)
    calc F (b - δ) - F (a + δ)
        = μ.real (Set.Icc (a + δ) (b - δ)) := (hF_icc (a + δ) (b - δ) hδ2).symm
      _ = ∫ y, (Set.Icc (a + δ) (b - δ)).indicator (fun _ => (1 : ℝ)) y ∂μ := by
          rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one]
      _ ≤ ∫ y, lowerTent a b δ y ∂μ :=
          integral_mono hint1 hint2 (indicator_le_lowerTent hδ)
  -- Pick δ > 0 from continuity of F at a and b.
  have hFa := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := a)) (ε / 4) (by linarith)
  have hFb := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := b)) (ε / 4) (by linarith)
  obtain ⟨δa, hδa_pos, hδa⟩ := hFa
  obtain ⟨δb, hδb_pos, hδb⟩ := hFb
  -- Upper bound holds for δ_up := min δa δb / 2 > 0.
  let δu : ℝ := min δa δb / 2
  have hδu_pos : 0 < δu := by positivity
  have hFu_diff : (F (b + δu) - F (a - δu)) - (F b - F a) < ε / 2 := by
    have h1 : |F (a - δu) - F a| < ε / 4 := by
      apply hδa
      rw [Real.dist_eq, show a - δu - a = -δu by ring, abs_neg, abs_of_pos hδu_pos]
      exact (half_lt_self (lt_min hδa_pos hδb_pos)).trans_le (min_le_left _ _)
    have h2 : |F (b + δu) - F b| < ε / 4 := by
      apply hδb
      rw [Real.dist_eq, show b + δu - b = δu by ring, abs_of_pos hδu_pos]
      exact (half_lt_self (lt_min hδa_pos hδb_pos)).trans_le (min_le_right _ _)
    linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
  have hup_lim : Tendsto (fun N : ℕ =>
      (∑ p ∈ Nat.primesBelow N, upperTent a b δu (x p)) / ((Nat.primesBelow N).card : ℝ))
      atTop (nhds (∫ y, upperTent a b δu y ∂μ)) :=
    tendsto_avg_all_primes_of_cofinite hs
      (fun p => upperTent_nonneg a b δu (x p))
      (fun p => upperTent_le_one a b δu (x p))
      (hequi (upperTent a b δu) (upperTent_nonneg a b δu) (upperTent_le_one a b δu))
  have hup_ev : ∀ᶠ N in atTop,
      (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ b)).card : ℝ) /
        ((Nat.primesBelow N).card : ℝ) < (F b - F a) + ε := by
    have hlt : ∫ y, upperTent a b δu y ∂μ < (F b - F a) + ε := by
      linarith [int_upper δu hδu_pos, hFu_diff]
    filter_upwards [hup_lim.eventually (eventually_lt_nhds hlt)] with N hN
    have hle : (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ b)).card : ℝ) ≤
        ∑ p ∈ Nat.primesBelow N, upperTent a b δu (x p) := by
      have hcard_eq : (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ b)).card : ℝ) =
          ∑ p ∈ Nat.primesBelow N, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x p) := by
        simp only [Set.indicator_apply, Set.mem_Icc, Finset.sum_boole]
      rw [hcard_eq]
      exact Finset.sum_le_sum fun p _ => indicator_le_upperTent hδu_pos (x p)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)) hN
  -- Lower bound: split on a = b vs a < b.
  have hlo_ev : ∀ᶠ N in atTop,
      (F b - F a) - ε <
        (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ b)).card : ℝ) /
          ((Nat.primesBelow N).card : ℝ) := by
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · refine Eventually.of_forall fun N => ?_
      have hnn : 0 ≤ (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ a)).card : ℝ) /
          ((Nat.primesBelow N).card : ℝ) := by positivity
      linarith
    · let δl : ℝ := min (min δa δb / 2) ((b - a) / 3)
      have hδl_pos : 0 < δl := by positivity
      have hδl2 : a + δl ≤ b - δl := by
        have : δl ≤ (b - a) / 3 := min_le_right _ _
        linarith
      have hFl_diff : (F b - F a) - (F (b - δl) - F (a + δl)) < ε / 2 := by
        have h1 : |F (a + δl) - F a| < ε / 4 := by
          apply hδa
          rw [Real.dist_eq, show a + δl - a = δl by ring, abs_of_pos hδl_pos]
          exact (min_le_left _ _).trans_lt ((half_lt_self (lt_min hδa_pos hδb_pos)).trans_le (min_le_left _ _))
        have h2 : |F (b - δl) - F b| < ε / 4 := by
          apply hδb
          rw [Real.dist_eq, show b - δl - b = -δl by ring, abs_neg, abs_of_pos hδl_pos]
          exact (min_le_left _ _).trans_lt ((half_lt_self (lt_min hδa_pos hδb_pos)).trans_le (min_le_right _ _))
        linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
      have hlo_lim : Tendsto (fun N : ℕ =>
          (∑ p ∈ Nat.primesBelow N, lowerTent a b δl (x p)) / ((Nat.primesBelow N).card : ℝ))
          atTop (nhds (∫ y, lowerTent a b δl y ∂μ)) :=
        tendsto_avg_all_primes_of_cofinite hs
          (fun p => lowerTent_nonneg a b δl (x p))
          (fun p => lowerTent_le_one a b δl (x p))
          (hequi (lowerTent a b δl) (lowerTent_nonneg a b δl) (lowerTent_le_one a b δl))
      have hgt : (F b - F a) - ε < ∫ y, lowerTent a b δl y ∂μ := by
        linarith [int_lower δl hδl_pos hδl2, hFl_diff]
      filter_upwards [hlo_lim.eventually (eventually_gt_nhds hgt)] with N hN
      have hge : ∑ p ∈ Nat.primesBelow N, lowerTent a b δl (x p) ≤
          (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ b)).card : ℝ) := by
        have hcard_eq : (((Nat.primesBelow N).filter (fun p => a ≤ x p ∧ x p ≤ b)).card : ℝ) =
            ∑ p ∈ Nat.primesBelow N, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x p) := by
          simp only [Set.indicator_apply, Set.mem_Icc, Finset.sum_boole]
        rw [hcard_eq]
        exact Finset.sum_le_sum fun p _ => lowerTent_le_indicator hδl_pos (x p)
      exact lt_of_lt_of_le hN (div_le_div_of_nonneg_right hge (Nat.cast_nonneg _))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hup_ev.and hlo_ev)
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq, abs_lt]
  obtain ⟨h1, h2⟩ := hN0 N hN
  exact ⟨by linarith, by linarith⟩

end SatoTateElliptic.Portmanteau
