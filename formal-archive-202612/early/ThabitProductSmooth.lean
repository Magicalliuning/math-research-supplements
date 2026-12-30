import ThabitFiniteSmoothTest

/-! Combine the three smooth divisor-sum tests at a common exponent. -/
namespace ThabitProductSmooth
open ArithmeticFunction
open ThabitSmoothDivisorSums (Smooth)
open ThabitRoughComposite (tripleAt)
open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)

private theorem mul_iff (x y : ℕ) : Smooth (x*y) ↔ Smooth x ∧ Smooth y := by
  constructor
  · rintro ⟨a,b,dv⟩
    exact ⟨⟨a,b,(dvd_mul_right x y).trans dv⟩,⟨a,b,(dvd_mul_left y x).trans dv⟩⟩
  · rintro ⟨⟨a,b,xd⟩,⟨c,d,yd⟩⟩
    refine ⟨a+c,b+d,?_⟩
    simpa only [pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_dvd_mul xd yd

theorem criterion {n : ℕ} (hn : 7<n)
    (one : (tripleAt n 0).Prime ↔ Smooth (sigma 1 (tripleAt n 0)))
    (two : (tripleAt n 1).Prime ↔ Smooth (sigma 1 (tripleAt n 1)))
    (three : (tripleAt n 2).Prime ↔ Smooth (sigma 1 (tripleAt n 2))) :
    Triple n ↔ Smooth (sigma 1 (product n)) := by
  obtain ⟨pq,pr,qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  change (_ ∧ _ ∧ _) ↔ Smooth (sigma 1 ((tripleAt n 0 * tripleAt n 1)*tripleAt n 2))
  rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),isMultiplicative_sigma.map_mul_of_coprime pq,
    mul_iff,mul_iff,←one,←two,←three]
  tauto

theorem at_exponents {n e f : ℕ} (hn : 7<n) (he : e=n-1) (hf : f=2*n-1)
    (first : (3*2^e-1).Prime ↔ Smooth (sigma 1 (3*2^e-1)))
    (second : (3*2^n-1).Prime ↔ Smooth (sigma 1 (3*2^n-1)))
    (third : (9*2^f-1).Prime ↔ Smooth (sigma 1 (9*2^f-1))) :
    Triple n ↔ Smooth (sigma 1 (product n)) := by
  subst e; subst f; exact criterion hn first second third

#print axioms at_exponents
#print axioms criterion
end ThabitProductSmooth
