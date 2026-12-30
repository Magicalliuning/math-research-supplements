import ThabitGridAt160228
import ThabitCheckpoint160227
import ThabitSmoothSupport

/-! Every short dyadic order is avoided here, yet the divisor sum has a prime
factor outside 2 and 3. Both ingredients are checked independently. -/
namespace ThabitOrderFailure160228
open ArithmeticFunction
open ThabitLogarithmicEscape (product)
open ThabitMersenneOrderGap (collision)
open ThabitIntervalSieve (Triple)

theorem composite : ¬Triple 160228 := fun h => ThabitCheckpoint160227.first_composite h.1

theorem divisor : ∃ p, p.Prime ∧ 3<p ∧ p∣sigma 1 (product 160228) :=
  (ThabitSmoothSupport.support _).mp (fun sm => composite (ThabitGridAt160228.criterion.mpr sm))

theorem order_and_divisor : (∀ j, 0<j → j ≤ 320488 → ¬collision 160228 j) ∧
    ∃ p, p.Prime ∧ 3<p ∧ p∣sigma 1 (product 160228) :=
  ⟨fun _ pos lim => ThabitGridAt160228.no_short pos lim,divisor⟩

#print axioms order_and_divisor
end ThabitOrderFailure160228
