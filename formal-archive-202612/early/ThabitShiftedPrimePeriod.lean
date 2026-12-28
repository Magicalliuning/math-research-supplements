import ThabitLogarithmicEscape

/-! Periods obtained from the predecessors of the primes up to a cutoff.
The last result states its analytic hypothesis explicitly. -/
namespace ThabitShiftedPrimePeriod
open ThabitLogarithmicEscape (product)
open Filter

def period (k : ℕ) := ((Finset.range (k+1)).filter Nat.Prime).lcm (· - 1)

theorem period_pos (k : ℕ) : 0 < period k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro p hp
  have := (Finset.mem_filter.mp hp).2.two_le
  omega

theorem predecessor_dvd {p k : ℕ} (hp : p.Prime) (hk : p ≤ k) : p-1 ∣ period k :=
  Finset.dvd_lcm (f := fun x : ℕ => x-1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)

private theorem odd_term {a e : ℕ} (ha : 0 < a) (he : 0 < e) : Odd (a*2^e-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ, ←Nat.mul_assoc]
  have := Nat.mul_pos ha (Nat.two_pow_pos j)
  exact Nat.odd_iff.mpr (by omega)

/-- On this entire progression, all prime divisors of the three target numbers exceed k. -/
theorem rough_on_class {k n p : ℕ} (hn : 7 < n) (hclass : period k ∣ n+1)
    (hp : p.Prime) (hd : p ∣ product n) : k < p := by
  by_contra! small
  by_cases two : p = 2
  · subst p
    have h := (odd_term (a:=3) (by decide) (by omega : 0<n-1)).mul
      (odd_term (a:=3) (by decide) (by omega : 0<n))
    have h' := h.mul (odd_term (a:=9) (by decide) (by omega : 0<2*n-1))
    change 2 ∣ (3*2^(n-1)-1)*(3*2^n-1)*(9*2^(2*n-1)-1) at hd
    have := Nat.odd_iff.mp h'; omega
  have cop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr
    (fun d => two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))).symm
  have power := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime hp] at power
  obtain ⟨t,ht⟩ := (predecessor_dvd hp small).trans hclass
  have one : 2^(n+1) ≡ 1 [MOD p] := by rw [ht,pow_mul]; simpa using power.pow t
  have hc := ThabitCyclotomicEscape.coprime_first_multiplier (by omega : 2≤n)
  exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hd one.symm.dvd')

/-- A sublinear logarithm of the shifted-prime lcm gives arbitrarily large constants
in the lower bound for each of the three numbers' prime factors. -/
theorem of_sublinear_period
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, Real.log (period k) ≤ ε*k)
    {C : ℝ} (hC : 0 < C) (N : ℕ) :
    ∃ n > N, 7 < n ∧ ∀ p, p.Prime → p ∣ product n → C*Real.log ((n+1 : ℕ) : ℝ) < p := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h (1/C) (by positivity))
  obtain ⟨k,hk,pk⟩ := Nat.exists_infinite_primes (max K (N+12))
  have hkK : K ≤ k := (le_max_left ..).trans hk
  have hkN : N+12 ≤ k := (le_max_right ..).trans hk
  have lower := Nat.le_of_dvd (period_pos k) (predecessor_dvd pk le_rfl)
  let n := period k-1
  have eq : n+1 = period k := by dsimp [n]; have := period_pos k; omega
  have large : 7 < n := by omega
  refine ⟨n,by omega,large,fun p hp hd => ?_⟩
  have cut : k < p := rough_on_class large (eq ▸ dvd_rfl) hp hd
  have bound := mul_le_mul_of_nonneg_left (hK k hkK) hC.le
  have factor : C * (1/C) = 1 := by field_simp
  rw [←mul_assoc,factor,one_mul] at bound
  rw [eq]
  exact bound.trans_lt (by exact_mod_cast cut)

#print axioms rough_on_class
#print axioms of_sublinear_period
end ThabitShiftedPrimePeriod
