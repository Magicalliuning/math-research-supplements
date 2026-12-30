import ThabitOrderCriterion
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Deterministic tests for the second prime and for factors supplied by earlier exponents. -/

namespace ThabitUniformTest

open ThabitNumber (thabitNumber)
open ThabitOrderCriterion (HasOrderPCertificate)

/-- The mod-8 condition fixes the order witness at base two for a safe prime. -/
theorem safe_prime_iff_two_pow {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (h8 : (2*p+1)%8=7) : (2*p+1).Prime ↔ 2^p ≡ 1 [MOD 2*p+1] := by
  constructor
  · intro hq
    let : Fact (2*p+1).Prime := ⟨hq⟩
    have hq2 : 2 < 2*p+1 := by have := hp.two_le; omega
    have h2 : (2 : ZMod (2*p+1)) ≠ 0 := by
      change (↑(2:ℕ) : ZMod (2*p+1)) ≠ 0
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun h => (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) h)
    have hs := (ZMod.exists_sq_eq_two_iff (p:=2*p+1) (by omega)).2 (Or.inr h8)
    have he := (ZMod.euler_criterion (2*p+1) h2).1 hs
    rw [show (2*p+1)/2=p by omega] at he
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using he)
  · intro h
    exact (ThabitOrderCriterion.q_prime_iff hp hpodd).2 ⟨2, by decide, h, by simp⟩

/-- If `K_m` is the larger of two consecutive primes, it supplies the exact period. -/
theorem order_of_earlier_pair {m : ℕ} (hm : 3 ≤ m)
    (hp : (thabitNumber (m-1)).Prime) (hq : (thabitNumber m).Prime) :
    orderOf (2 : ZMod (thabitNumber m)) = thabitNumber (m-1) := by
  let p := thabitNumber (m-1)
  have hpow : (2:ℕ)^m = 2^(m-1)*2 := by
    conv_lhs => rw [show m=m-1+1 by omega, pow_succ]
  have he : thabitNumber m = 2*p+1 := by
    dsimp [p, thabitNumber]; rw [hpow]; have := Nat.two_pow_pos (m-1); omega
  have h8 : (2*p+1)%8=7 := by
    rw [←he]; unfold thabitNumber
    have hh : (2:ℕ)^m = 2^(m-3)*8 := by
      conv_lhs => rw [show m=m-3+3 by omega, pow_add]
      rfl
    rw [hh]; have := Nat.two_pow_pos (m-3); omega
  have hlarge : 2 < p := by
    have hfour : (2:ℕ)^2 ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [p,thabitNumber]; omega
  have hc := (safe_prime_iff_two_pow hp (hp.odd_of_ne_two (by omega)) h8).1 (he ▸ hq)
  rw [he]
  let : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime
  · simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).2 hc
  · intro h
    have hmod : (2 : ℕ) ≡ 1 [MOD 2*p+1] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using h)
    change 2 % (2*p+1) = 1 % (2*p+1) at hmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    contradiction

/-- The periods of the three divisibility tests have the same modulus.  The third
class is written as `2*t ≡ 1`, avoiding division in the congruence. -/
theorem earlier_pair_divisors {m : ℕ} (hm : 3 ≤ m)
    (hp : (thabitNumber (m-1)).Prime) (hq : (thabitNumber m).Prime) (t : ℕ) :
    let n := m+t
    let p := thabitNumber (m-1)
    let q := thabitNumber m
    (q ∣ thabitNumber (n-1) ↔ t ≡ 1 [MOD p]) ∧
    (q ∣ thabitNumber n ↔ t ≡ 0 [MOD p]) ∧
    (q ∣ 9*2^(2*n-1)-1 ↔ 2*t ≡ 1 [MOD p]) := by
  let n := m+t
  let p := thabitNumber (m-1)
  let q := thabitNumber m
  let : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := 2
  have hq1 : q+1 = 3*2^m := by dsimp [q, thabitNumber]; have := Nat.two_pow_pos m; omega
  have hbase : 3*z^m = 1 := by
    have h := congrArg (fun a : ℕ => (a : ZMod q)) hq1
    simpa only [z, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      ZMod.natCast_self, zero_add] using h.symm
  have hn : 0 < n := by dsimp [n]; omega
  have hQ : (thabitNumber n : ZMod q)+1 = z^t := by
    have h : thabitNumber n+1 = 3*2^n := by dsimp [thabitNumber]; have := Nat.two_pow_pos n; omega
    have hz := congrArg (fun a : ℕ => (a : ZMod q)) h
    push_cast at hz
    calc (thabitNumber n : ZMod q)+1 = 3*z^(m+t) := hz
         _ = z^t := by rw [pow_add, ← mul_assoc, hbase, one_mul]
  have hP : 2*(thabitNumber (n-1) : ZMod q)+2 = z^t := by
    have h : 2*thabitNumber (n-1)+1 = thabitNumber n := by
      have e : (2:ℕ)^n = 2^(n-1)*2 := by conv_lhs => rw [show n=n-1+1 by omega, pow_succ]
      unfold thabitNumber; rw [e]; have := Nat.two_pow_pos (n-1); omega
    have hz := congrArg (fun a : ℕ => (a : ZMod q)) h
    push_cast at hz
    linear_combination hz + hQ
  have hR : 2*((9*2^(2*n-1)-1 : ℕ):ZMod q)+2 = z^(2*t) := by
    have h : 2*(9*2^(2*n-1)-1)+2 = (thabitNumber n+1)^2 := by
      have e : (2:ℕ)^(2*n-1)*2 = (2^n)^2 := by
        rw [← pow_succ, ← pow_mul, show 2*n-1+1=n*2 by omega]
      have h1 : thabitNumber n+1=3*2^n := by dsimp [thabitNumber]; have := Nat.two_pow_pos n; omega
      rw [h1]; have hpos := Nat.two_pow_pos (2*n-1)
      have hsub : 9*2^(2*n-1)-1+1=9*2^(2*n-1) := by omega
      nlinarith only [e,hsub]
    have hz := congrArg (fun a : ℕ => (a : ZMod q)) h
    push_cast at hz
    rw [hz, hQ, Nat.mul_comm 2 t, pow_mul]
  have ho : orderOf z = p := order_of_earlier_pair hm hp hq
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos,
    by simpa only [← ho] using pow_orderOf_eq_one z⟩
  have htwo : (2:ZMod q) ≠ 0 := by
    change (↑(2:ℕ):ZMod q) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    have hqbig : 2 < q := by
      have : (2:ℕ)^3 ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
      omega
    exact fun h => (not_le_of_gt hqbig) (Nat.le_of_dvd (by decide) h)
  have test (a e : ℕ) (h : 2*(a : ZMod q)+2 = z^e) : q ∣ a ↔ e ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_zero_iff, ← ho, ← hfin.pow_eq_pow_iff_modEq, pow_one]
    constructor
    · intro ha; simpa only [ha, mul_zero, zero_add] using h.symm
    · intro he
      have hmul : (2:ZMod q)*(a:ZMod q)=0 := by change z^e=2 at he; linear_combination h + he
      exact (mul_eq_zero.mp hmul).resolve_left htwo
  refine ⟨test _ _ hP, ?_, test _ _ hR⟩
  change q ∣ thabitNumber n ↔ t ≡ 0 [MOD p]
  rw [← ZMod.natCast_eq_zero_iff, ← ho, ← hfin.pow_eq_pow_iff_modEq, pow_zero]
  constructor
  · intro he; simpa only [he, zero_add] using hQ.symm
  · intro he; linear_combination hQ + he

#print axioms safe_prime_iff_two_pow
#print axioms order_of_earlier_pair
#print axioms earlier_pair_divisors

end ThabitUniformTest
