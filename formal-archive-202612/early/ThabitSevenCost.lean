import ThabitValuationDeficit

/-! Uniform bounds on the two-part of the divisor sum of every divisor of a Thābit entry,
including entries divisible by seven. -/
namespace ThabitSevenCost
open ThabitDyadicSigma (sigmaPart)
open ThabitDyadicProducts (Allowed)

def ExceptSeven (m : ℕ) := ∀ p, p.Prime → p∣m → 5 ≤ p ∧ (∀ t : ℕ, p+1=2^t → p=7)

theorem entry {a e : ℕ} (coef : a=3 ∨ a=9) (he : 0 < e) : ExceptSeven (a*2^e-1) := by
  intro p pp dv
  have pos := Nat.mul_pos (by omega : 0 < a) (Nat.two_pow_pos e)
  have base : a*2^e-1+1=a*2^e := Nat.sub_add_cancel pos
  have two : 2∣a*2^e := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)) a
  have three : 3∣a*2^e := dvd_mul_of_dvd_left (by rcases coef with rfl|rfl <;> decide) _
  have five : 5 ≤ p := by
    by_contra! small; have lower := pp.two_le
    interval_cases p <;> omega
  refine ⟨five,?_⟩
  intro t eq
  have ht : 2 ≤ t := by by_contra! small; interval_cases t <;> norm_num at eq <;> omega
  have id : p=2^t-1 := by omega
  rw [id] at dv
  rcases coef with rfl|rfl
  · have dj := ((ThabitMersenneDivisors.iff_dvd ht 1 e).mp dv).2
    have := Nat.le_of_dvd (by decide : 0 < 1) dj; omega
  · have dj := ((ThabitMersenneDivisors.iff_dvd ht 3 e).mp dv).2
    have dis := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dj
    rw [show t=3 by omega] at eq; omega

private theorem seven (k : ℕ) : sigmaPart (7^k) ≤ 2*7^k := by
  by_cases low : k ≤ 1
  · interval_cases k <;> decide +kernel
  have lim := ThabitDyadicSigma.repeated (p:=7) (by decide) (by decide) (by decide) (show 2 ≤ k by omega)
  omega

theorem bounds {m : ℕ} (hm : 0 < m) (good : ExceptSeven m) :
    2^m.primeFactors.card*sigmaPart m ≤ 4*m ∧ sigmaPart m ≤ 2*m := by
  obtain ⟨k,u,no,fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 7 (by decide)
  have up : 0 < u := by by_contra! h; simp [show u=0 by omega] at fac; omega
  have ud : u∣m := fac ▸ dvd_mul_left ..
  have ok : Allowed u := by
    intro p pp dv
    obtain ⟨large,only⟩ := good p pp (dv.trans ud)
    exact ⟨large,fun t eq => no (only t eq ▸ dv)⟩
  have cost := (ThabitValuationDeficit.factor_cost u up ok).2
  have small := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans cost
  by_cases zero : k=0
  · simp [zero] at fac; rw [fac]; omega
  have pk : Nat.Prime 7 := by decide
  have cop := (pk.coprime_iff_not_dvd.mpr no).pow_left k
  rw [fac,cop.primeFactors_mul,Finset.card_union_of_disjoint cop.disjoint_primeFactors,
    Nat.primeFactors_pow 7 zero,pk.primeFactors,Finset.card_singleton,pow_add,pow_one,
    ThabitDyadicSigma.sigmaPart_mul (pow_pos pk.pos _) up cop]
  have one := Nat.mul_le_mul (seven k) small
  have many := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (seven k) cost)
  constructor
  · nlinarith only [many]
  · nlinarith only [one]

#print axioms entry
#print axioms bounds
end ThabitSevenCost
