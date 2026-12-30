import FormalConjectures.Wikipedia.ThabitNumber
import Mathlib.FieldTheory.Finite.Basic

/-! Exact collision classes for *every* earlier whole Thabit number, including composites. -/

namespace ThabitEarlierDivisors

open ThabitNumber (thabitNumber)

/-- Period of doubling modulo the complete Thabit number. -/
noncomputable def period (m : ℕ) : ℕ := orderOf (2 : ZMod (thabitNumber m))

private theorem doubling_unit {m : ℕ} (hm : 0 < m) : Nat.Coprime 2 (thabitNumber m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  apply Nat.coprime_two_left.mpr
  unfold thabitNumber
  have hpos := Nat.two_pow_pos k
  refine ⟨3*2^k-1, ?_⟩
  rw [pow_succ]; omega

theorem period_pos {m : ℕ} (hm : 0 < m) : 0 < period m := by
  let q := thabitNumber m
  have hq : 0 < q := by dsimp [q,thabitNumber]; have := Nat.two_pow_pos m; omega
  have h := Nat.ModEq.pow_totient (doubling_unit hm)
  have hpow : (2:ZMod q)^q.totient=1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  exact (isOfFinOrder_iff_pow_eq_one.2 ⟨q.totient, Nat.totient_pos.mpr hq, hpow⟩).orderOf_pos

private theorem first_collision (m e : ℕ) :
    thabitNumber m ∣ thabitNumber (m+e) ↔ period m ∣ e := by
  let q := thabitNumber m
  have base : 3*2^m ≡ 1 [MOD q] := Nat.modEq_sub (by have := Nat.two_pow_pos m; omega)
  have hpos := Nat.two_pow_pos (m+e)
  have hx : 3*2^(m+e) ≡ 2^e [MOD q] := by
    rw [pow_add, ← Nat.mul_assoc]; simpa only [one_mul] using base.mul_right (2^e)
  have hd : q ∣ thabitNumber (m+e) ↔ 1 ≡ 3*2^(m+e) [MOD q] := by
    unfold thabitNumber; exact (Nat.modEq_iff_dvd' (by omega)).symm
  rw [hd, show (1 ≡ 3*2^(m+e) [MOD q]) ↔ 1 ≡ 2^e [MOD q] from
    ⟨fun h => h.trans hx, fun h => h.trans hx.symm⟩]
  rw [period, orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
                          (ZMod.natCast_eq_natCast_iff _ _ _).2 h.symm,
         fun h => ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by
           simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h)).symm⟩

/-- The third test uses `2*t-1`, which is positive because `t≥2`. -/
theorem collisions (m : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    let n := m+t
    (thabitNumber m ∣ thabitNumber (n-1) ↔ period m ∣ t-1) ∧
    (thabitNumber m ∣ thabitNumber n ↔ period m ∣ t) ∧
    (thabitNumber m ∣ 9*2^(2*n-1)-1 ↔ period m ∣ 2*t-1) := by
  dsimp only
  refine ⟨?_, first_collision m _, ?_⟩
  · rw [show m+t-1=m+(t-1) by omega]; exact first_collision m _
  let q := thabitNumber m
  have base : 3*2^m ≡ 1 [MOD q] := Nat.modEq_sub (by have := Nat.two_pow_pos m; omega)
  have he : 9*2^(2*(m+t)-1)=(3*2^m)^2*2^(2*t-1) := by
    rw [show 2*(m+t)-1=m*2+(2*t-1) by omega, pow_add, pow_mul]; ring
  have hx : 9*2^(2*(m+t)-1) ≡ 2^(2*t-1) [MOD q] := by
    rw [he]; simpa only [one_pow,one_mul] using (base.pow 2).mul_right (2^(2*t-1))
  have hpos := Nat.two_pow_pos (2*(m+t)-1)
  change q ∣ 9*2^(2*(m+t)-1)-1 ↔ _
  rw [← Nat.modEq_iff_dvd' (by omega : 1 ≤ 9*2^(2*(m+t)-1)),
    show (1 ≡ 9*2^(2*(m+t)-1) [MOD q]) ↔ 1 ≡ 2^(2*t-1) [MOD q] from
      ⟨fun h => h.trans hx, fun h => h.trans hx.symm⟩]
  rw [period, orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
                         (ZMod.natCast_eq_natCast_iff _ _ _).2 h.symm,
         fun h => ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by
           simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h)).symm⟩

#print axioms period_pos
#print axioms collisions

end ThabitEarlierDivisors
