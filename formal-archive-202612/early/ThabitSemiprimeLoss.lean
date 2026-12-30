import ThabitCubicDivisors
import ThabitDyadicProducts

/-! The divisor sum of a product of two primes has a linear valuation loss at each entry. -/
namespace ThabitSemiprimeLoss
open ArithmeticFunction

theorem bound {a e p q : ℕ} (form : a=3 ∨ a=9 ∧ Odd e) (he : 10 ≤ e)
    (pp : p.Prime) (qp : q.Prime) (fac : a*2^e-1=p*q) :
    padicValNat 2 (sigma 1 (a*2^e-1)) ≤ e/3+2 := by
  have ap : 0 < a := by rcases form with h|h <;> omega
  have pos := Nat.mul_pos ap (Nat.two_pow_pos e)
  have dvd : 4∣a*2^e := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : 2 ≤ e)) a
  have residue : p*q%4=3 := by have := Nat.mod_eq_zero_of_dvd dvd; omega
  rw [Nat.mul_mod] at residue
  have split : p%4=1 ∧ q%4=3 ∨ p%4=3 ∧ q%4=1 := by
    have pm := Nat.mod_lt p (by decide : 0 < 4); have qm := Nat.mod_lt q (by decide : 0 < 4)
    generalize p%4=x at pm residue ⊢; generalize q%4=y at qm residue ⊢
    revert residue
    interval_cases x <;> interval_cases y <;> decide
  have cop : p.Coprime q := (Nat.coprime_primes pp qp).mpr (by intro eq; subst q; omega)
  have cap {b c : ℕ} (bp : b.Prime) (cp : c.Prime) (eq : a*2^e-1=b*c) :
      padicValNat 2 (b+1) < e/3+2 := by
    by_contra! hi
    exact ThabitCubicDivisors.exclude_sign form he bp.one_lt cp.one_lt eq (Or.inl ((padicValNat_dvd_iff_le (Nat.succ_ne_zero b)).mpr hi))
  have low {b : ℕ} (h : b%4=1) : padicValNat 2 (b+1) ≤ 1 := by
    by_contra! high
    have dv : 4∣b+1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero b)).mpr (by omega : 2 ≤ padicValNat 2 (b+1))
    omega
  have ph := cap pp qp fac
  have qh := cap qp pp (fac.trans (Nat.mul_comm ..))
  rw [fac,isMultiplicative_sigma.map_mul_of_coprime cop,ThabitDyadicProducts.sigma_prime pp,
    ThabitDyadicProducts.sigma_prime qp,padicValNat.mul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)]
  change padicValNat 2 (p+1)+padicValNat 2 (q+1) ≤ e/3+2
  rcases split with h|h
  · have := low h.1; omega
  · have := low h.2; omega

#print axioms bound
end ThabitSemiprimeLoss
