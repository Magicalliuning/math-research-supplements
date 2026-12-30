import Mathlib

namespace E86Quantifier

noncomputable def err (r _n : ℕ) : ℝ := 1 / ((r : ℝ) + 2)

theorem each_positive (r : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ err r n := by
  refine ⟨err r 0, ?_, fun n => le_rfl⟩
  unfold err
  positivity

theorem precision (ρ : ℝ) (h : 0 < ρ) : ∃ r : ℕ, ∀ n, err r n < ρ := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/ρ)
  refine ⟨r, fun n => ?_⟩
  unfold err
  rw [div_lt_iff₀ (by positivity : 0 < (r : ℝ)+2)]
  rw [div_lt_iff₀ h] at hr
  nlinarith

theorem no_joint : ¬∃ c : ℝ, 0 < c ∧ ∀ r, ∃ N, ∀ n ≥ N, c ≤ err r n := by
  rintro ⟨c,h,h'⟩
  obtain ⟨r,h₁⟩ := precision c h
  obtain ⟨N,h₂⟩ := h' r
  exact (not_lt.mpr (h₂ N le_rfl)) (h₁ N)

theorem contraposition (e : ℕ → ℕ → ℝ)
    (h : ¬ ∀ ρ : ℝ, 0 < ρ → ∃ r, ∃ N, ∀ n ≥ N, e r n < ρ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r N, ∃ n ≥ N, ρ ≤ e r n := by
  push Not at h
  exact h

end E86Quantifier

#print axioms E86Quantifier.each_positive
#print axioms E86Quantifier.precision
#print axioms E86Quantifier.no_joint
#print axioms E86Quantifier.contraposition
