module

public import GudermannPairs.Classification

/-! The real parametrization of Case 7, uniqueness of the index, and
the π instance of Example 6.19 from Jesse D. Wei and Guo Wei. -/
@[expose] public noncomputable section
namespace GudermannPairs
open scoped Real

theorem scaled_iff {y : ℝ} (hy : 0 < y) (r : ℕ) :
    IsAlgebraic ℚ (scaledMoment r y) ↔
      ∃ b : ℝ, 0 < b ∧ IsAlgebraic ℚ b ∧ y = b * (2 / π) ^ (2 * r) := by
  have hn : (π / 2) ^ (2 * r) ≠ 0 := by positivity
  have hi : (2 / π) ^ (2 * r) = ((π / 2) ^ (2 * r))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hi]
  constructor
  · intro h
    refine ⟨-scaledMoment r y, ?_, h.neg, ?_⟩
    · simp only [scaledMoment, neg_mul, neg_neg]; positivity
    · simp only [scaledMoment, neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  · rintro ⟨b, _, hb, rfl⟩
    simpa only [scaledMoment, neg_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one] using hb.neg

theorem at_most_one (hS : SchanuelBound) {y : ℝ} (hy : 0 < y)
    {r s : ℕ} (hr : IsAlgebraic ℚ (scaledMoment r y))
    (hs : IsAlgebraic ℚ (scaledMoment s y)) : r = s := by
  have hle : ∀ i j : ℕ, IsAlgebraic ℚ (scaledMoment i y) →
      IsAlgebraic ℚ (scaledMoment j y) → i ≤ j := by
    intro i j hi hj
    by_contra! hlt
    have hneg : 0 < -scaledMoment j y := by
      simp only [scaledMoment, neg_mul, neg_neg]; positivity
    have he : scaledMoment (i - j) (-scaledMoment j y) = scaledMoment i y := by
      simp only [scaledMoment, neg_neg, mul_assoc, ← pow_add,
        show 2 * j + 2 * (i - j) = 2 * i by omega]
    exact scaled_trans_of_y_alg hS (by omega : 0 < i - j) hneg hj.neg (he.symm ▸ hi)
  exact le_antisymm (hle r s hr hs) (hle s r hs hr)

theorem gd_pi (hS : SchanuelBound) : Transcendental ℚ (gd π) := by
  intro h
  exact y_over_pi hS ⟨Real.pi_pos, rfl⟩ h (alg_mem (IntermediateField.subset_adjoin ℚ _ rfl))

#print axioms scaled_iff
#print axioms at_most_one
#print axioms gd_pi
end GudermannPairs
