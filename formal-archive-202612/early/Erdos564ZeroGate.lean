import Mathlib.Tactic

namespace Erdos564ZeroGate

/-- Sum of the degrees of all new one-, two-, and three-slot evaluations
when one new direction is added to a k-dimensional common zero space. -/
theorem cubic_budget (k : Nat) : 3*k^2 + 6*k + 3 = 3*(k+1)^2 := by ring

/-- A finite measure has a surviving outcome after excluding a bad union and
a degenerate set. Integer counts suffice on the uniform sample space. -/
theorem survives {α : Type*} [DecidableEq α] (good bad dep : Finset α)
    (h : bad.card + dep.card < good.card) : ∃ x ∈ good, x ∉ bad ∧ x ∉ dep := by
  classical
  by_contra! hn
  have sub : good ⊆ bad ∪ dep := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ (hn x hx hb)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

/-- The budget for the negative base-two logarithm of a joint zero density
under repeated addition of a test. -/
theorem density_budget {A B : ℝ} (ha : 0 ≤ A) (f : Nat → ℝ) (h0 : f 0 = 0)
    (hs : ∀ j, f (j+1) ≤ A * f j + B) (k : Nat) :
    f k ≤ B * ∑ i ∈ Finset.range k, A^i := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_left ih ha
    calc f (k+1) ≤ A * (B * ∑ i ∈ Finset.range k, A^i) + B := by linarith only [hs k, hmul]
         _ = B * ∑ i ∈ Finset.range (k+1), A^i := by
           rw [Finset.sum_range_succ']
           simp only [pow_succ, pow_zero, ← Finset.sum_mul]
           ring

/-- Count new slots with multiplicity in the ordered cubic evaluations, with
`old` fixed generators and `fresh` new ones. -/
theorem marked_cubic_slots (old fresh : Nat) :
    3 * fresh * old^2 + 6 * fresh^2 * old + 3 * fresh^3 =
      3 * fresh * (old + fresh)^2 := by ring

/-- Cancel the old-space event in the upper bound for a conditional error. -/
theorem conditional_error {good old error marginal loss : ℝ}
    (hg : 0 < good) (hm : 0 ≤ marginal) (hl : old ≤ loss * good)
    (hu : error ≤ old * marginal) : error / good ≤ loss * marginal := by
  apply (div_le_iff₀ hg).2
  calc error ≤ old * marginal := hu
       _ ≤ (loss * good) * marginal := mul_le_mul_of_nonneg_right hl hm
       _ = (loss * marginal) * good := by ring

#print axioms marked_cubic_slots
#print axioms conditional_error
#print axioms cubic_budget
#print axioms survives
#print axioms density_budget
end Erdos564ZeroGate
