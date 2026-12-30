import FormalConjectures.Wikipedia.ThabitNumber
import Mathlib.Data.Nat.ModEq

/-! Lower bounds for positive periods of `2` modulo a Thabit number. -/

namespace ThabitPeriodBound

open ThabitNumber (thabitNumber)

private theorem two_pow_lt_thabitNumber (m : ℕ) : 2 ^ m < thabitNumber m := by
  unfold thabitNumber
  have := Nat.two_pow_pos m
  omega

private theorem three_mul_two_pow_modEq_one (m : ℕ) :
    3 * 2 ^ m ≡ 1 [MOD thabitNumber m] :=
  Nat.modEq_sub (Nat.mul_pos (by decide) (Nat.two_pow_pos m))

/-- For a positive period `t` modulo `K_m`, the quotient `t / m` satisfies
`K_m ≤ 3 ^ (t / m)`. -/
theorem thabitNumber_le_three_pow_div {m t : ℕ} (hm : 1 ≤ m) (ht : 0 < t)
    (hperiod : 2 ^ t ≡ 1 [MOD thabitNumber m]) : thabitNumber m ≤ 3 ^ (t / m) := by
  let u := t / m
  let v := t % m
  have hsplit : m * u + v = t := Nat.div_add_mod t m
  have hv : v < m := Nat.mod_lt t hm
  -- Multiplying the period congruence by `3 ^ u` leaves `2 ^ v` on the left.
  have hres : 2 ^ v ≡ 3 ^ u [MOD thabitNumber m] := calc
    2 ^ v ≡ (3 * 2 ^ m) ^ u * 2 ^ v [MOD thabitNumber m] := by
      simpa only [one_pow, one_mul] using
        ((three_mul_two_pow_modEq_one m).pow u).symm.mul_right (2 ^ v)
    _ = 3 ^ u * 2 ^ t := by rw [← hsplit, pow_add, pow_mul, mul_pow, Nat.mul_assoc]
    _ ≡ 3 ^ u [MOD thabitNumber m] := by
      simpa only [mul_one] using hperiod.mul_left (3 ^ u)
  by_contra! hsmall
  have hvsmall : 2 ^ v < thabitNumber m :=
    (Nat.pow_le_pow_right (by decide) hv.le).trans_lt (two_pow_lt_thabitNumber m)
  have heq : 2 ^ v = 3 ^ u := hres.eq_of_lt_of_lt hvsmall hsmall
  -- The common value is odd, so the power of two, then the power of three, must be one.
  have hv0 : v = 0 := by
    have hodd : Odd (3 ^ u : ℕ) := (by decide : Odd (3 : ℕ)).pow
    obtain ⟨a, ha⟩ := hodd
    cases hvk : v with
    | zero => rfl
    | succ k => rw [hvk, pow_succ] at heq; omega
  have hu0 : u = 0 := by
    rw [hv0, pow_zero] at heq
    cases huk : u with
    | zero => rfl
    | succ k => rw [huk, pow_succ] at heq; omega
  exact ht.ne' (by simpa [hu0, hv0] using hsplit.symm)

/-- Every positive period of `2` modulo `K_m` is at least `m * (m / 2 + 1)`. -/
theorem period_lower_bound {m t : ℕ} (hm : 1 ≤ m) (ht : 0 < t)
    (hperiod : 2 ^ t ≡ 1 [MOD thabitNumber m]) : m * (m / 2 + 1) ≤ t := by
  let u := t / m
  have hu : m / 2 + 1 ≤ u := by
    by_contra! hsmall
    have hpow : (3 : ℕ) ^ u ≤ 2 ^ m := calc
      3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by decide) u
      _ = 2 ^ (2 * u) := (pow_mul (2 : ℕ) 2 u).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    exact (two_pow_lt_thabitNumber m).not_ge
      ((thabitNumber_le_three_pow_div hm ht hperiod).trans hpow)
  exact (Nat.mul_le_mul_left m hu).trans (Nat.mul_div_le t m)

/-- If `a ≡ 1` and the modulus divides `a * 2 ^ e - 1`, then `e` is a period. -/
private theorem period_of_dvd_mul_two_pow_sub_one {M a e : ℕ} (ha : 0 < a)
    (hunit : a ≡ 1 [MOD M]) (hd : M ∣ a * 2 ^ e - 1) : 2 ^ e ≡ 1 [MOD M] := calc
  2 ^ e ≡ a * 2 ^ e [MOD M] := by simpa only [one_mul] using hunit.symm.mul_right (2 ^ e)
  _ ≡ 1 [MOD M] := ((Nat.modEq_iff_dvd' (Nat.mul_pos ha (Nat.two_pow_pos e))).mpr hd).symm

/-- A Thabit divisor of any of the three candidates at index `n` has index at most `√(4n)`
whenever `m + 1 < n`. -/
theorem sq_le_four_mul_of_dvd {m n : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hd : thabitNumber m ∣ thabitNumber (n - 1) ∨ thabitNumber m ∣ thabitNumber n ∨
      thabitNumber m ∣ 9 * 2 ^ (2 * n - 1) - 1) : m ^ 2 ≤ 4 * n := by
  have bound {e : ℕ} (he : 0 < e) (hen : e ≤ 2 * n)
      (hperiod : 2 ^ e ≡ 1 [MOD thabitNumber m]) : m ^ 2 ≤ 4 * n := by
    have hle := period_lower_bound hm he hperiod
    calc
      m ^ 2 = m * m := pow_two m
      _ ≤ m * (2 * (m / 2 + 1)) := Nat.mul_le_mul_left m (by omega)
      _ = 2 * (m * (m / 2 + 1)) := by ac_rfl
      _ ≤ 4 * n := by omega
  have hbase := three_mul_two_pow_modEq_one m
  have hpos : 0 < 3 * 2 ^ m := Nat.mul_pos (by decide) (Nat.two_pow_pos m)
  -- Both linear candidates use the shift `k - m`, for `k = n - 1` or `k = n`.
  have linear {k : ℕ} (hk : m < k) (hkn : k ≤ n) (hdiv : thabitNumber m ∣ thabitNumber k) :
      m ^ 2 ≤ 4 * n := by
    apply bound (e := k - m) (by omega) (by omega)
    apply period_of_dvd_mul_two_pow_sub_one hpos hbase
    rwa [Nat.mul_assoc, ← pow_add, show m + (k - m) = k by omega]
  rcases hd with h | h | h
  · exact linear (by omega) (by omega) h
  · exact linear (by omega) le_rfl h
  · -- The third candidate uses the square of `3 * 2 ^ m` and the shift `2 * (n - m) - 1`.
    let e := 2 * (n - m) - 1
    have hsplit : 2 * n - 1 = m * 2 + e := by dsimp [e]; omega
    apply bound (e := e) (by dsimp [e]; omega) (by dsimp [e]; omega)
    apply period_of_dvd_mul_two_pow_sub_one (pow_pos hpos 2)
      (by simpa only [one_pow] using hbase.pow 2)
    simpa only [hsplit, pow_add, mul_pow, ← pow_mul, show (3 : ℕ) ^ 2 = 9 by decide,
      Nat.mul_assoc] using h

#print axioms thabitNumber_le_three_pow_div
#print axioms period_lower_bound
#print axioms sq_le_four_mul_of_dvd

end ThabitPeriodBound
