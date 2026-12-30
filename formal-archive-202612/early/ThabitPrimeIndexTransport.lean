import ThabitUnitaryBlock

/-! Transfer all three entries along a common exponent progression modulo an odd integer. -/
namespace ThabitPrimeIndexTransport
open ThabitRoughComposite (tripleAt)
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)

private theorem odd_positive (a e : ℕ) (ha : 1 < a) (he : 0 < e) : 0<a*2^e-1 ∧ Odd (a*2^e-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ,←Nat.mul_assoc]; have := Nat.mul_pos (by omega : 0<a) (Nat.two_pow_pos j); exact ⟨by omega,Nat.odd_iff.mpr (by omega)⟩

theorem properties {n : ℕ} (hn : 7<n) (i : Fin 3) : 0<tripleAt n i ∧ Odd (tripleAt n i) := by
  fin_cases i
  · exact odd_positive 3 (n-1) (by decide) (by omega)
  · exact odd_positive 3 n (by decide) (by omega)
  · exact odd_positive 9 (2*n-1) (by decide) (by omega)

theorem product_dvd {n d : ℕ} (i : Fin 3) (hd : d∣tripleAt n i) : d∣ThabitLogarithmicEscape.product n := by
  fin_cases i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_right hd _

private theorem shift {a e D : ℕ} (ha : 0 < a) (odd : Odd D) (k : ℕ) :
    a*2^(e+D.totient*k)-1 ≡ a*2^e-1 [MOD D] := by
  have z := (Nat.ModEq.pow_totient odd.coprime_two_left).pow k
  rw [←pow_mul,one_pow] at z
  have eq := z.mul_left (a*2^e)
  rw [mul_one,Nat.mul_assoc,←pow_add] at eq
  apply Nat.ModEq.add_right_cancel' 1
  simpa only [Nat.sub_add_cancel (Nat.mul_pos ha (Nat.two_pow_pos _))] using eq

theorem advance {n m D : ℕ} (hn : 7<n) (lt : n < m) (odd : Odd D)
    (same : m≡n [MOD D.totient]) (i : Fin 3) :
    tripleAt m i ≡ tripleAt n i [MOD D] ∧ tripleAt n i≤tripleAt m i := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' lt.le).mp same.symm
  have mEq : m=n+D.totient*t := by omega
  have mono (a e f : ℕ) (h : e ≤ f) : a*2^e-1≤a*2^f-1 := Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)) _
  fin_cases i
  · change 3*2^(m-1)-1≡3*2^(n-1)-1 [MOD D] ∧ _
    refine ⟨?_,mono 3 (n-1) (m-1) (by omega)⟩
    rw [show m-1=n-1+D.totient*t by omega]; exact shift (by decide) odd t
  · refine ⟨?_,mono 3 n m lt.le⟩
    change 3*2^m-1≡3*2^n-1 [MOD D]; rw [mEq]; exact shift (by decide) odd t
  · change 9*2^(2*m-1)-1≡9*2^(2*n-1)-1 [MOD D] ∧ _
    have eq : 2*m-1=2*n-1+D.totient*(t*2) := by rw [←Nat.mul_assoc]; omega
    refine ⟨?_,mono 9 (2*n-1) (2*m-1) (by omega)⟩
    rw [eq]; exact shift (by decide) odd _

#print axioms advance
#print axioms properties
end ThabitPrimeIndexTransport
