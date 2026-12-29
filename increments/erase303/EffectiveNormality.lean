import TVNormality
/-!
# Effective quantitative base-10 normality and event-probability rates for OEIS A303462

Derives explicit quantitative equidistribution rates for individual blocks, digits, and
arbitrary finite word events in the true greedy A303462 digit stream `D` from
`TVNormality.tv_bound`:

* `tvDist_event_le`: for any finite probability laws `P, Q` and event `E`,
  `|∑ x ∈ E, P x - ∑ x ∈ E, Q x| ≤ tvDist P Q`.
* `event_freq_rate`: for every `M ≥ 2`, `h ≥ 1`, and event `E : Finset (Fin h → Fin 10)`,
  `|∑ u ∈ E, empLaw M h u - (E.card : ℝ) / 10^h| ≤ 800 * Real.sqrt (h / Real.logb 2 M)`.
* `block_freq_rate`: for every `M ≥ 2`, `h ≥ 1`, and every `h`-digit word `u`,
  `|empLaw M h u - 1 / 10^h| ≤ 800 * Real.sqrt (h / Real.logb 2 M)`.
* `digit_freq_rate`: for every `M ≥ 2` and every digit `d : Fin 10`,
  `|empLaw M 1 (fun _ => d) - 1 / 10| ≤ 800 / Real.sqrt (Real.logb 2 M)`.
* `block_lower_explicit`: for every `h ≥ 1`, every `h`-digit word `u`, and every
  `M ≥ 2 ^ (2 ^ 22 * h * 10 ^ (2 * h))`,
  `1 / (2 * 10^h) ≤ empLaw M h u`, hence `u` occurs at least `M / (2 * 10^h)` times
  in `D[0, M)`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Total variation distance bounds the probability discrepancy of any event `E`. -/
theorem tvDist_event_le {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hsumP : ∑ x, P x = 1) (hsumQ : ∑ x, Q x = 1) (E : Finset α) :
    |∑ x ∈ E, P x - ∑ x ∈ E, Q x| ≤ tvDist P Q := by
  have hcomp : ∑ x ∈ E, (P x - Q x) + ∑ x ∈ Eᶜ, (P x - Q x) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, hsumP, hsumQ, sub_self]
  have h1 : |∑ x ∈ E, (P x - Q x)| ≤ ∑ x ∈ E, |P x - Q x| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ E, (P x - Q x)| ≤ ∑ x ∈ Eᶜ, |P x - Q x| := by
    have heq : ∑ x ∈ E, (P x - Q x) = -(∑ x ∈ Eᶜ, (P x - Q x)) := by linarith
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ x ∈ E, |P x - Q x| + ∑ x ∈ Eᶜ, |P x - Q x| = ∑ x : α, |P x - Q x| :=
    Finset.sum_add_sum_compl E (fun x => |P x - Q x|)
  rw [← Finset.sum_sub_distrib]
  unfold tvDist
  linarith

/-- Quantitative discrepancy bound for any finite word event `E ⊆ (Fin h → Fin 10)`. -/
theorem event_freq_rate {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (E : Finset (Fin h → Fin 10)) :
    |∑ u ∈ E, empLaw M h u - (E.card : ℝ) / (10 : ℝ) ^ h| ≤
      800 * Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) := by
  have hsumP : ∑ u : Fin h → Fin 10, empLaw M h u = 1 := sum_empLaw (by omega) h
  have hsumQ : ∑ u : Fin h → Fin 10, (unifLaw (α := Fin h → Fin 10) u) = 1 := by
    unfold unifLaw
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := Fin h → Fin 10)).ne')
  have hQE : ∑ u ∈ E, (unifLaw (α := Fin h → Fin 10) u) = (E.card : ℝ) / (10 : ℝ) ^ h := by
    unfold unifLaw
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [← hQE]
  exact (tvDist_event_le (empLaw M h) unifLaw hsumP hsumQ E).trans (tv_bound hM hh)

/-- Pointwise quantitative frequency rate for every `h`-digit block `u`. -/
theorem block_freq_rate {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (u : Fin h → Fin 10) :
    |empLaw M h u - 1 / (10 : ℝ) ^ h| ≤
      800 * Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) := by
  simpa only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] using
    event_freq_rate hM hh ({u} : Finset (Fin h → Fin 10))

/-- Pointwise quantitative frequency rate for every base-10 digit `d : Fin 10`. -/
theorem digit_freq_rate {M : ℕ} (hM : 2 ≤ M) (d : Fin 10) :
    |empLaw M 1 (fun _ => d) - 1 / 10| ≤
      800 / Real.sqrt (Real.logb 2 (M : ℝ)) := by
  have h := block_freq_rate hM (by decide : 1 ≤ 1) (fun _ : Fin 1 => d)
  simp only [Nat.cast_one, pow_one, one_div] at h ⊢
  rw [Real.sqrt_inv, ← div_eq_mul_inv] at h
  exact h

/-- Explicit finite-cutoff positive-frequency guarantee for every `h`-digit word `u`:
once `M ≥ 2 ^ (2 ^ 22 * h * 10 ^ (2 * h))`, `u` occurs with frequency at least `1 / (2 * 10^h)`. -/
theorem block_lower_explicit {M h : ℕ} (hh : 1 ≤ h) (u : Fin h → Fin 10)
    (hM : 2 ^ (2 ^ 22 * h * 10 ^ (2 * h)) ≤ M) :
    1 / (2 * (10 : ℝ) ^ h) ≤ empLaw M h u := by
  have hpow_pos : 1 ≤ 2 ^ 22 * h * 10 ^ (2 * h) := by
    have : 1 ≤ 10 ^ (2 * h) := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ 22 * h * 10 ^ (2 * h)) := Nat.pow_le_pow_right (by decide) hpow_pos
      _ ≤ M := hM
  have hrate := block_freq_rate hM2 hh u
  have hlog : ((2 ^ 22 * h * 10 ^ (2 * h) : ℕ) : ℝ) ≤ Real.logb 2 (M : ℝ) := by
    have hMr : ((2 : ℝ) ^ (2 ^ 22 * h * 10 ^ (2 * h))) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hMr
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlb
  have hlog_pos : (0 : ℝ) < Real.logb 2 (M : ℝ) := by
    have : (0 : ℝ) < ((2 ^ 22 * h * 10 ^ (2 * h) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 ^ 22 * h * 10 ^ (2 * h))
    linarith
  have hdiv : (h : ℝ) / Real.logb 2 (M : ℝ) ≤ 1 / (2 ^ 22 * (10 : ℝ) ^ (2 * h)) := by
    rw [div_le_div_iff₀ hlog_pos (by positivity)]
    have h1 : (h : ℝ) * (2 ^ 22 * (10 : ℝ) ^ (2 * h)) =
        ((2 ^ 22 * h * 10 ^ (2 * h) : ℕ) : ℝ) := by push_cast; ring
    linarith
  have hsqrt : Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) ≤ 1 / (2048 * (10 : ℝ) ^ h) := by
    have hsq : (1 / (2048 * (10 : ℝ) ^ h)) ^ 2 = 1 / (2 ^ 22 * (10 : ℝ) ^ (2 * h)) := by
      rw [div_pow, one_pow, mul_pow, ← pow_mul, show h * 2 = 2 * h by ring]
      norm_num
    rw [← hsq] at hdiv
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hdiv⟩
  have h800 : 800 * Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) ≤ 1 / (2 * (10 : ℝ) ^ h) := by
    have h1 : 800 * Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) ≤
        800 * (1 / (2048 * (10 : ℝ) ^ h)) := by linarith
    have h2 : 800 * (1 / (2048 * (10 : ℝ) ^ h)) ≤ 1 / (2 * (10 : ℝ) ^ h) := by
      have hp : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
      rw [show 800 * (1 / (2048 * (10 : ℝ) ^ h)) = 800 / (2048 * (10 : ℝ) ^ h) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hlow : 1 / (10 : ℝ) ^ h - 800 * Real.sqrt ((h : ℝ) / Real.logb 2 (M : ℝ)) ≤ empLaw M h u := by
    linarith [(abs_sub_le_iff.mp hrate).2]
  have hhalf : 1 / (2 * (10 : ℝ) ^ h) = 1 / (10 : ℝ) ^ h - 1 / (2 * (10 : ℝ) ^ h) := by ring
  linarith

end
end Suffix303
#print axioms Suffix303.tvDist_event_le
#print axioms Suffix303.event_freq_rate
#print axioms Suffix303.block_freq_rate
#print axioms Suffix303.digit_freq_rate
#print axioms Suffix303.block_lower_explicit
