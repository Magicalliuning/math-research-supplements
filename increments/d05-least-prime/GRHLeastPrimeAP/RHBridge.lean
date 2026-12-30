/-
Copyright 2026 Magicalliuning.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import GRHLeastPrimeAP.Defs
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! # From the critical-strip statement for Dirichlet L-functions to Mathlib RH -/
@[expose] public section

namespace GRHLeastPrimeAP

/-- Outside the open strip the only zeta zeros are the negative even integers.
The value at zero is handled before dividing by the archimedean factor. -/
lemma zeta_zero_in_strip {s : ℂ} (h : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, lt_of_not_ge (fun hs => riemannZeta_ne_zero_of_one_le_re hs h)⟩
  by_contra! hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at h
  have hr : 1 ≤ (1 - s).re := by simp [hs]
  have hz := riemannZeta_ne_zero_of_one_le_re hr
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1)), completedRiemannZeta_one_sub] at hz
  rw [riemannZeta_def_of_ne_zero hs0] at h
  have hc : completedRiemannZeta s ≠ 0 := by
    intro he
    rw [he, zero_div] at hz
    exact hz rfl
  have hg := (div_eq_zero_iff.mp h).resolve_left hc
  obtain ⟨n, he⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg
  cases n with
  | zero => exact hs0 (by simpa using he)
  | succ n =>
    apply htriv
    refine ⟨n, ?_⟩
    simpa [neg_mul] using he

theorem riemannHypothesis_of_dirichletLZerosOnLine (hGRH : DirichletLZerosOnLine) :
    RiemannHypothesis := by
  intro s h htriv h1
  obtain ⟨hl, hu⟩ := zeta_zero_in_strip h htriv h1
  exact hGRH 1 1 s hl hu (by simpa only [DirichletCharacter.LFunction_modOne_eq] using h)

end GRHLeastPrimeAP
#print axioms GRHLeastPrimeAP.riemannHypothesis_of_dirichletLZerosOnLine
