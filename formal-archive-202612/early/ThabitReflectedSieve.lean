import ThabitTransferClasses

/-! Reflect the entire three-entry finite divisor sieve into shifted exponentials
using one period for doubling. The equalities preserve the full gcd. -/
namespace ThabitReflectedSieve
open ThabitNumber (thabitNumber)
open ThabitPrimeSieve (third)

private theorem reflection {a e f d : ℕ} (pos : 0 < a) (size : a≤2^f) (per : 2^(e+f) ≡ 1 [MOD d]) :
    d ∣ a*2^e-1 ↔ d ∣ 2^f-a := by
  rw [←Nat.modEq_iff_dvd' (Nat.mul_pos pos (Nat.two_pow_pos e)),←Nat.modEq_iff_dvd' size]
  constructor
  · intro h
    change 1 ≡ a*2^e [MOD d] at h
    calc a ≡ a*2^(e+f) [MOD d] := by simpa only [mul_one] using per.symm.mul_left a
         _ = (a*2^e)*2^f := by rw [pow_add,mul_assoc]
         _ ≡ 2^f [MOD d] := by simpa only [one_mul] using h.symm.mul_right (2^f)
  · intro h
    calc 1 ≡ 2^(e+f) [MOD d] := per.symm
         _ = 2^f*2^e := by rw [pow_add,Nat.mul_comm]
         _ ≡ a*2^e [MOD d] := h.symm.mul_right (2^e)

theorem gcd_reflected {a e f D : ℕ} (pos : 0 < a) (size : a≤2^f) (per : 2^(e+f) ≡ 1 [MOD D]) :
    D.gcd (a*2^e-1)=D.gcd (2^f-a) := by
  have law (c : ℕ) (dv : c∣D) := reflection pos size (per.of_dvd dv)
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((law _ (Nat.gcd_dvd_left ..)).mp (Nat.gcd_dvd_right ..))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((law _ (Nat.gcd_dvd_left ..)).mpr (Nat.gcd_dvd_right ..))

theorem triple {n m D : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (per : 2^(n+m) ≡ 1 [MOD D]) :
    D.gcd (thabitNumber (n-1))=D.gcd (2^(m+1)-3) ∧
    D.gcd (thabitNumber n)=D.gcd (2^m-3) ∧ D.gcd (third n)=D.gcd (2^(2*m+1)-9) := by
  have size (k : ℕ) (hk : 2≤k) : 3≤2^k := le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk)
  refine ⟨gcd_reflected (by decide) (size _ (by omega)) (by simpa only [show n-1+(m+1)=n+m by omega] using per),gcd_reflected (by decide) (size _ hm) per,?_⟩
  have size9 : 9≤2^(2*m+1) := le_trans (by decide : 9≤2^4) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  apply gcd_reflected (by decide) size9
  rw [show 2*n-1+(2*m+1)=(n+m)*2 by omega,pow_mul]
  simpa only [one_pow] using per.pow 2

#print axioms gcd_reflected
#print axioms triple
end ThabitReflectedSieve
