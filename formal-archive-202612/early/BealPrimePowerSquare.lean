import BealOddPrimeSplit
import BealQuarticReduction

namespace BealPrimePowerSquare

/-- An even square plus an odd base raised to any exponent greater than two
cannot equal an odd prime raised to an even exponent at least four.
The case of a fourfold exponent uses the published (2,4,n) theorem. -/
theorem even_square (quartic : BealQuarticReduction.SquareFourth) {a b q x k : ℕ}
    (oa : Odd a) (eb : Even b) (hb : 0 < b) (cop : a.Coprime b)
    (hq : q.Prime) (oq : Odd q) (hx : 2 < x) (hk : 2 ≤ k) :
    a^x+b^2 ≠ q^(2*k) := by
  intro eqn
  by_cases four : 4 ∣ x
  · obtain ⟨i,rfl⟩ := four
    apply quartic b (a^i) q (2*k) hb (Nat.pow_pos (n := i) oa.pos)
      (cop.pow_left i).symm (by omega)
    simpa only [← pow_mul,Nat.mul_comm i 4, Nat.add_comm (b^2)] using eqn
  have target : a^x+b^2 = (q^k)^2 := by
    simpa only [← pow_mul,Nat.mul_comm k 2] using eqn
  by_cases two : 2 ∣ x
  · obtain ⟨j,hj⟩ := two
    have oj : Odd j := Nat.odd_iff.mpr (by omega)
    apply BealOddPrimeSplit.no_squared_prime_power (oa.pow (n := 2)) eb hb
      (cop.pow_left 2) hq oq oj (by omega)
    simpa only [← pow_mul,← hj] using target
  · exact BealOddPrimeSplit.no_squared_prime_power oa eb hb cop hq oq
      (Nat.odd_iff.mpr (by omega)) hx target

#print axioms even_square
end BealPrimePowerSquare
