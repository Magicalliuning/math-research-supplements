import SerreUniformity.SmallNorms
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Positivity

/-!
# The remaining prime case is already principal

The local test forces the leading coefficient to be one in every
reduced form of prime absolute discriminant greater than 28.
No information about the class group enters this implication.
-/

namespace SerreUniformity

theorem one_of_prime_discriminant {d : ℕ} (hp : d.Prime) (hd : 28 < d)
    (h : SmallFormObstruction d) {a b c : ℤ} (ha : 0 < a)
    (hb : |b| ≤ a) (hc : a ≤ c) (he : b ^ 2 - 4 * a * c = -(d : ℤ)) : a = 1 := by
  have hd' : (28 : ℤ) < d := by exact_mod_cast hd
  have hs : 3 * a ^ 2 ≤ (d : ℤ) := by
    have hsq := (sq_le_sq₀ (abs_nonneg b) ha.le).mpr hb
    rw [sq_abs] at hsq
    nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  by_contra hne
  have ha2 : 2 ≤ a := by omega
  have hlt : 4 * a < (d : ℤ) := by nlinarith
  let A := a.toNat
  let C := c.toNat
  let B := b.natAbs
  have hA : (A : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hC : (C : ℤ) = c := Int.toNat_of_nonneg (ha.le.trans hc)
  have hB : (B : ℤ) = |b| := Int.natCast_natAbs b
  have hn : 4 * A * C = B ^ 2 + d := by
    have hh : 4 * (A : ℤ) * C = (B : ℤ) ^ 2 + d := by
      rw [hA, hB, hC, sq_abs]
      linarith
    exact_mod_cast hh
  let p := A.minFac
  have hA2 : 2 ≤ A := by omega
  have hpr : p.Prime := Nat.minFac_prime (n := A) (by omega)
  have hle : p ≤ A := Nat.minFac_le (by omega)
  have hsmall : 4 * p ^ 1 < d := by rw [pow_one]; omega
  obtain ⟨r, hr⟩ := Nat.minFac_dvd A
  change A = p * r at hr
  have hq : 4 * p ^ 1 * (r * C) = B ^ 2 + d := by
    rw [← hn, hr]; ring
  have hpB := (h p 1 B (r * C) hpr le_rfl (by decide) hsmall hq).1
  have hpd : p ∣ d := by
    apply (Nat.dvd_add_right (dvd_pow hpB (by decide : 2 ≠ 0))).mp
    rw [← hq, pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hpd' := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hpd
  rw [pow_one] at hsmall
  omega

#print axioms one_of_prime_discriminant
end SerreUniformity
