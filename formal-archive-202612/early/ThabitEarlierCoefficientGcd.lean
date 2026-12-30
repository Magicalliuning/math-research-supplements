import ThabitTransferClasses

/-! Exact gcd formulas turn collisions with earlier coefficient terms into checks
against Mersenne numbers. The formulas retain composite factors and multiplicities. -/
namespace ThabitEarlierCoefficientGcd
open ThabitPrimeSieve (third)
open ThabitNumber (thabitNumber)

private theorem scaled {b u x d : ℕ} (hu : 0 < u)
    (hb : b+1=u*x) (one : x≡1 [MOD d]) : b≡u-1 [MOD d] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [hb,Nat.sub_add_cancel hu]
  simpa only [mul_one] using one.mul_left u

private theorem short {b k d : ℕ} (h : b≡k [MOD d]) : d.gcd b=d.gcd k := by
  simpa only [Nat.gcd_comm d b,Nat.gcd_comm d k] using h.gcd_eq

/-- Consecutive coefficient sequences have identical collision factors to a Mersenne term. -/
theorem same_coefficient (a e f : ℕ) (ha : 0 < a) (le : e ≤ f) :
    (a*2^e-1).gcd (a*2^f-1)=(a*2^e-1).gcd (2^(f-e)-1) := by
  let x:=a*2^e
  have pos : 0 < x := Nat.mul_pos ha (Nat.two_pow_pos _)
  have one : x≡1 [MOD x-1] := Nat.modEq_sub pos
  apply short
  apply scaled (x:=x) (Nat.two_pow_pos _) _ one
  rw [Nat.sub_add_cancel (Nat.mul_pos ha (Nat.two_pow_pos f))]
  dsimp [x]; rw [show f=(f-e)+e by omega] at ⊢; simp only [Nat.add_sub_cancel,pow_add]; ring

/-- For a later linear index, remove the earlier third coefficient by squaring its linear seed. -/
theorem third_against_linear {m e : ℕ} (hm : 0 < m) (le : m ≤ e) :
    (thabitNumber e).gcd (third m)=(thabitNumber e).gcd (2^(2*(e-m)+1)-1) := by
  let d := thabitNumber e
  let u := 2^(2*(e-m)+1)
  let r := third m
  have pos : 0 < u := Nat.two_pow_pos _
  have lin : 3*2^e≡1 [MOD d] := Nat.modEq_sub (Nat.mul_pos (by decide : 0<3) (Nat.two_pow_pos _))
  have eq : u*(r+1)=(3*2^e)^2 := by
    dsimp [u,r,third]; rw [Nat.sub_add_cancel (Nat.mul_pos (by decide : 0<9) (Nat.two_pow_pos _)),mul_pow,←pow_mul]
    rw [show e*2=(2*(e-m)+1)+(2*m-1) by omega,pow_add]; ring
  have one : u*(r+1)≡1 [MOD d] := by rw [eq]; simpa using lin.pow 2
  have iff (c : ℕ) (cd : c∣d) : c∣r ↔ c∣u-1 := by
    have h := one.of_dvd cd
    rw [←Nat.modEq_iff_dvd' pos]
    constructor
    · intro dv
      have oneR : r+1≡1 [MOD c] := by simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right 1
      exact h.symm.trans (by simpa only [mul_one] using oneR.mul_left u)
    · intro hu
      change 1 ≡ u [MOD c] at hu
      have rOne : r+1≡1 [MOD c] := by
        simpa only [one_mul] using (hu.mul_right (r+1)).trans h
      simpa using rOne.symm.dvd'
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((iff _ (Nat.gcd_dvd_left ..)).mp (Nat.gcd_dvd_right ..))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((iff _ (Nat.gcd_dvd_left ..)).mpr (Nat.gcd_dvd_right ..))

#print axioms same_coefficient
#print axioms third_against_linear
end ThabitEarlierCoefficientGcd
