import KLNormality
/-!
# Effective KL Block Appearance, Growing-Window Coverage, and Entropy Rate for OEIS A303462

Derives sharp effective consequences of `KLNormality.kl_bound` (`kl M h ≤ 25000 * h^2 / log₂ M`),
improving quadratically in `10^h` over TV/Pinsker bounds:

* `kl_tendsto_zero`: for every fixed block length `h ≥ 1`, `kl M h → 0` as `M → ∞`.
* `entropy_rate_tendsto`: for every `h ≥ 1`, the length-`h` empirical Shannon entropy rate
  `shannonEnt (empLaw M h) / h` converges unconditionally to `Real.log 10`.
* `block_first_occurrence_kl`: every `h`-digit decimal block `u : Fin h → Fin 10` appears
  in `D[0, M)` for `M ≥ 2 ^ (25000 * h^2 * 10^h + 1)` — cutting the exponent in `log₂ M`
  from `O(h * 10^(2h))` (via `TVNormality`) down to `O(h^2 * 10^h)`.
* `growing_window_seen_fraction`: for any `c ≥ 1`, `h ≥ 1`, and `M ≥ 2 ^ (25000 * c * h^2)`
  (polynomial `O(h^2)` in `log₂ M`, allowing `h = Θ(√(log₂ M))`), at least `(1 - 1 / c) * 10^h`
  distinct `h`-digit blocks occur in `D[0, M)`.
* `event_avoid_measure_bound`: any event `E ⊆ (Fin h → Fin 10)` avoided on `[0, M)` has
  uniform measure `|E| / 10^h ≤ 25000 * h^2 / log₂ M`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

private theorem logb2_tendsto_atTop :
    Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun M : ℕ => Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have heq : (fun M : ℕ => Real.logb 2 (M : ℝ)) = fun M : ℕ => Real.log (M : ℝ) * (Real.log 2)⁻¹ := by
    funext M; rw [Real.logb, div_eq_mul_inv]
  rw [heq]
  exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hpos) h1

/-- For every fixed `h ≥ 1`, the empirical KL divergence `kl M h` tends to `0` as `M → ∞`. -/
theorem kl_tendsto_zero {h : ℕ} (hh : 1 ≤ h) :
    Filter.Tendsto (fun M : ℕ => kl M h) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun M : ℕ => 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop logb2_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact gibbs_ineq _ _ (empLaw_nonneg M h) (fun _ => by unfold unifLaw; positivity)
      (sum_empLaw (by omega) h) (by unfold unifLaw; simp) (fun _ _ => by unfold unifLaw; positivity)
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact kl_bound hM hh

/-- Unconditional asymptotic Shannon entropy rate: for every `h ≥ 1`,
`shannonEnt (empLaw M h) / h → Real.log 10` as `M → ∞`. -/
theorem entropy_rate_tendsto {h : ℕ} (hh : 1 ≤ h) :
    Filter.Tendsto (fun M : ℕ => shannonEnt (empLaw M h) / (h : ℝ))
      Filter.atTop (nhds (Real.log 10)) := by
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hsub : Filter.Tendsto (fun M : ℕ => Real.log 10 - kl M h / (h : ℝ))
      Filter.atTop (nhds (Real.log 10)) := by
    have h1 := (kl_tendsto_zero hh).div_const (h : ℝ)
    simpa only [zero_div, sub_zero] using tendsto_const_nhds.sub h1
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM
  have hkl := klDiv_unif_eq_sub_shannonEnt (empLaw M h) (sum_empLaw (by omega) h)
  have hc : (Fintype.card (Fin h → Fin 10) : ℝ) = (10 : ℝ) ^ h := by simp
  rw [hc, Real.log_pow] at hkl
  change kl M h = (h : ℝ) * Real.log 10 - shannonEnt (empLaw M h) at hkl
  rw [hkl]
  field_simp [hh_pos.ne']
  ring

/-- Sharp effective first-occurrence bound from KL divergence: every `h`-digit block
`u : Fin h → Fin 10` occurs in `D[0, M)` whenever `M ≥ 2 ^ (25000 * h^2 * 10^h + 1)`.
This reduces the exponent in `log₂ M` from `O(h * 10^(2h))` (via TV/Pinsker) to `O(h^2 * 10^h)`. -/
theorem block_first_occurrence_kl {M h : ℕ} (hh : 1 ≤ h)
    (hM : 2 ^ (25000 * h ^ 2 * 10 ^ h + 1) ≤ M)
    (u : Fin h → Fin 10) :
    ∃ y < M, ∀ j : Fin h, D (y + j.val) = (u j).val := by
  by_contra hmiss
  push Not at hmiss
  have hpow_ge2 : 2 ≤ 2 ^ (25000 * h ^ 2 * 10 ^ h + 1) := by
    have h1 : 1 ≤ 25000 * h ^ 2 * 10 ^ h + 1 := by omega
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (25000 * h ^ 2 * 10 ^ h + 1) := Nat.pow_le_pow_right (by decide) h1
  have hM2 : 2 ≤ M := hpow_ge2.trans hM
  have hbd := missing_blocks_kl_bound hM2 hh
  let missing : Finset (Fin h → Fin 10) :=
    Finset.univ.filter fun w => ¬∃ y < M, ∀ j : Fin h, D (y + j.val) = (w j).val
  have hu_mem : u ∈ missing := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
    rintro ⟨y, hy, hall⟩; obtain ⟨j, hj⟩ := hmiss y hy; exact hj (hall j)⟩
  have hcard_ge1 : (1 : ℝ) ≤ (missing.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨u, hu_mem⟩
  have hlog_ge : (25000 * (h : ℝ) ^ 2 * (10 : ℝ) ^ h + 1) ≤ Real.logb 2 (M : ℝ) := by
    have hR : ((2 : ℝ) ^ (25000 * h ^ 2 * 10 ^ h + 1)) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlg
    have hcast : ((25000 * h ^ 2 * 10 ^ h + 1 : ℕ) : ℝ) =
        25000 * (h : ℝ) ^ 2 * (10 : ℝ) ^ h + 1 := by push_cast; ring
    linarith
  have hlog_pos : 0 < Real.logb 2 (M : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 25000 * (h : ℝ) ^ 2 * (10 : ℝ) ^ h + 1) hlog_ge
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  have hlower : 1 / (10 : ℝ) ^ h ≤ (missing.card : ℝ) / (10 : ℝ) ^ h :=
    div_le_div_of_nonneg_right hcard_ge1 h10_pos.le
  have hle : 1 / (10 : ℝ) ^ h ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := hlower.trans hbd
  rw [div_le_div_iff₀ h10_pos hlog_pos] at hle
  linarith

/-- Growing-window block coverage: for any `c ≥ 1`, `h ≥ 1`, and `M ≥ 2 ^ (25000 * c * h^2)`
(polynomial `O(h^2)` in `log₂ M`), the fraction of `h`-digit blocks seen in `D[0, M)`
is at least `1 - 1 / c`. -/
theorem growing_window_seen_fraction {M h c : ℕ} (hh : 1 ≤ h) (hc : 1 ≤ c)
    (hM : 2 ^ (25000 * c * h ^ 2) ≤ M) :
    let seen := Finset.univ.filter fun u : Fin h → Fin 10 =>
      ∃ y < M, ∀ j : Fin h, D (y + j.val) = (u j).val
    1 - 1 / (c : ℝ) ≤ (seen.card : ℝ) / (10 : ℝ) ^ h := by
  intro seen
  have hpow_ge1 : 1 ≤ 25000 * c * h ^ 2 := by
    have h1 : 1 ≤ h ^ 2 := one_le_pow₀ hh
    have h2 : 1 ≤ c * h ^ 2 := Nat.mul_le_mul hc h1
    rw [mul_assoc]; omega
  have hM2 : 2 ≤ M := le_trans (by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (25000 * c * h ^ 2) := Nat.pow_le_pow_right (by decide) hpow_ge1) hM
  let missing := Finset.univ.filter fun u : Fin h → Fin 10 =>
    ¬∃ y < M, ∀ j : Fin h, D (y + j.val) = (u j).val
  have hmiss_bd : (missing.card : ℝ) / (10 : ℝ) ^ h ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) :=
    missing_blocks_kl_bound hM2 hh
  have hsum_card : seen.card + missing.card = 10 ^ h := by
    have hdisj : Disjoint seen missing := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : seen ∪ missing = Finset.univ := by
      ext u; simp only [seen, missing, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hsum_R : (seen.card : ℝ) / (10 : ℝ) ^ h + (missing.card : ℝ) / (10 : ℝ) ^ h = 1 := by
    rw [← add_div, show (seen.card : ℝ) + (missing.card : ℝ) = (10 : ℝ) ^ h by exact_mod_cast hsum_card,
      div_self (by positivity)]
  have hlog_ge : 25000 * (c : ℝ) * (h : ℝ) ^ 2 ≤ Real.logb 2 (M : ℝ) := by
    have hR : ((2 : ℝ) ^ (25000 * c * h ^ 2)) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlg
    exact_mod_cast hlg
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hhr : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
  have hlog_pos : 0 < Real.logb 2 (M : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 25000 * (c : ℝ) * (h : ℝ) ^ 2) hlog_ge
  have hdiv : 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) ≤ 1 / (c : ℝ) := by
    rw [div_le_div_iff₀ hlog_pos hcr]
    linarith
  linarith

/-- Any event `E ⊆ (Fin h → Fin 10)` avoided on `[0, M)` has uniform measure at most
`25000 * h^2 / log₂ M`. -/
theorem event_avoid_measure_bound {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h)
    (E : Finset (Fin h → Fin 10))
    (havoid : ∀ u ∈ E, ¬∃ y < M, ∀ j : Fin h, D (y + j.val) = (u j).val) :
    (E.card : ℝ) / (10 : ℝ) ^ h ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  let missing := Finset.univ.filter fun u : Fin h → Fin 10 =>
    ¬∃ y < M, ∀ j : Fin h, D (y + j.val) = (u j).val
  have hsub : E ⊆ missing := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, havoid u hu⟩
  have hle : (E.card : ℝ) ≤ (missing.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  exact (div_le_div_of_nonneg_right hle (by positivity)).trans (missing_blocks_kl_bound hM hh)

end
end Suffix303
#print axioms Suffix303.kl_tendsto_zero
#print axioms Suffix303.entropy_rate_tendsto
#print axioms Suffix303.block_first_occurrence_kl
#print axioms Suffix303.growing_window_seen_fraction
#print axioms Suffix303.event_avoid_measure_bound
