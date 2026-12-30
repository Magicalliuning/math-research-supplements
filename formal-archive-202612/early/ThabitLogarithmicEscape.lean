import ThabitCyclotomicEscape
import Mathlib.NumberTheory.Chebyshev

/-! Quantitative limits on searching for a small common obstruction. At the
exponent `2*lcm(1,…,k)-1` every prime divisor of every member exceeds `2*k+1`.
Chebyshev's upper bound controls the size of that exponent. -/
namespace ThabitLogarithmicEscape
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)

abbrev product (n : ℕ) := thabitNumber (n-1)*thabitNumber n*third n
def index (k : ℕ) := 2*Nat.lcmUpto k-1

private theorem dvd_lcm {a k : ℕ} (h : a∈Finset.Icc 1 k) : a ∣ Nat.lcmUpto k :=
  Finset.dvd_lcm (f:=id) h

private theorem index_add_one (k : ℕ) : index k+1=2*Nat.lcmUpto k := by
  have := Nat.lcmUpto_pos k; unfold index; omega

private theorem index_lower {k : ℕ} (hk : 1≤k) : 2*k - 1 ≤ index k := by
  have d := dvd_lcm (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩)
  have bound := Nat.le_of_dvd (Nat.lcmUpto_pos k) d; unfold index; omega

private theorem odd_member {a e : ℕ} (ha : 0<a) (he : 0<e) : Odd (a*2^e-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ,←Nat.mul_assoc]; have := Nat.mul_pos ha (Nat.two_pow_pos j)
  exact Nat.odd_iff.mpr (by omega)

/-- Every odd prime up to the cutoff has `p-1` dividing the selected `n+1`. -/
theorem rough {k p : ℕ} (hk : 5≤k) (hp : p.Prime) (hd : p ∣ product (index k)) : 2*k+1 < p := by
  let n := index k
  have hn : 7<n := by dsimp [n]; have := index_lower (by omega : 1≤k); omega
  by_contra! bound
  by_cases even : p=2
  · subst p
    have h := (odd_member (a:=3) (by decide) (by omega : 0<n-1)).mul
      (odd_member (a:=3) (by decide) (by omega : 0<n))
    have full := h.mul (odd_member (a:=9) (by decide) (by omega : 0<2*n-1))
    change 2 ∣ (3*2^(n-1)-1)*(3*2^n-1)*(9*2^(2*n-1)-1) at hd
    have := Nat.odd_iff.mp full; omega
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two even
  have div : j ∣ Nat.lcmUpto k := dvd_lcm (Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega,by omega⟩)
  have per : p-1 ∣ n+1 := by
    dsimp [n]; rw [index_add_one,show p-1=2*j by omega]; exact Nat.mul_dvd_mul_left 2 div
  have cop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (fun d => even ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))).symm
  have power := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime hp] at power
  obtain ⟨t,ht⟩ := per
  have one : 2^(n+1) ≡ 1 [MOD p] := by rw [ht,pow_mul]; simpa using power.pow t
  have two : p ∣ 2^(n+1)-1 := one.symm.dvd'
  have hc := ThabitCyclotomicEscape.coprime_first_multiplier (by omega : 2≤n)
  exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hd two)

/-- The size bound uses natural logarithms. -/
theorem log_index {k : ℕ} (hk : 1≤k) :
    Real.log ((index k+1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log 4*k + 2*Real.sqrt k*Real.log k := by
  rw [index_add_one,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num)
    (by exact_mod_cast Nat.lcmUpto_ne_zero k),←Chebyshev.psi_eq_log_lcmUpto]
  have limit := Chebyshev.psi_le (x:=(k:ℝ)) (by exact_mod_cast hk); linarith

/-- No search restricted to prime factors up to one third of the logarithm
of the exponent can rule out every exponent above a fixed threshold. -/
theorem unbounded (N : ℕ) : ∃ n>N, 7<n ∧ ∀ p, p.Prime → p ∣ product n →
    Real.log ((n+1 : ℕ) : ℝ) < 3*p := by
  let k := N+9
  have hk : 5≤k := by dsimp [k]; omega
  have lower := index_lower (by omega : 1≤k)
  have hkN : N < k := by dsimp [k]; omega
  refine ⟨index k,by omega,by omega,fun p hp hd => ?_⟩
  have big := rough hk hp hd
  have psi := Chebyshev.psi_le_const_mul_self (x:=(k:ℝ)) (by positivity)
  have l2 : Real.log 2 < 1 := lt_of_lt_of_le (Real.log_lt_sub_one_of_pos (by norm_num : 0<(2:ℝ)) (by norm_num)) (by norm_num)
  have l4 : Real.log 4<2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num; linarith
  have kp : (2:ℝ)*k+1 < p := by exact_mod_cast big
  have h6 := mul_le_mul_of_nonneg_right (by linarith : Real.log 4+4≤6) (by positivity : 0≤(k:ℝ))
  rw [index_add_one,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num)
    (by exact_mod_cast Nat.lcmUpto_ne_zero k),←Chebyshev.psi_eq_log_lcmUpto]
  linarith

#print axioms rough
#print axioms log_index
#print axioms unbounded
end ThabitLogarithmicEscape
