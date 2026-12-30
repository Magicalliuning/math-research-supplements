import ThabitTripleDyadic

/-! The dyadic divisibility condition with its exact exceptional small index. -/
namespace ThabitExponentCriterion
open ArithmeticFunction
open ThabitLogarithmicEscape (product)

theorem all_exponents {a e : ℕ} (coef : a=3 ∨ a=9) (he : 1≤e) :
    (2^e ∣ sigma 1 (a*2^e-1)) ↔ (a*2^e-1).Prime ∨ (a=9 ∧ e=2) := by
  by_cases high : 5≤e
  · have no : e≠2 := by omega
    simp only [no,and_false,or_false]
    exact (ThabitDyadicPrimality.prime_iff coef high).symm
  · have ub : e≤4 := by omega
    rcases coef with rfl|rfl <;> interval_cases e <;> decide +kernel

#print axioms all_exponents
end ThabitExponentCriterion
