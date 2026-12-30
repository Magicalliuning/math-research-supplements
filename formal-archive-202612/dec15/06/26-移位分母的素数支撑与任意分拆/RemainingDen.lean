import Mathlib

/-! Local denominator, orientation and factor-distribution identities. -/
namespace A402459.RemainingDen

theorem reverseShift (A B X Y P T Q : ℤ) (h : P * T = Q + 1) :
    -T * (A * P * X - B * Y) = B * T * Y - A * X - A * X * Q := by
  linear_combination -A * X * h

theorem reversedGcdInput (A B X Y P T Q r : ℤ) (h : P * T = Q + 1) (hr : r ∣ Q) :
    r ∣ A * P * X - B * Y ↔ r ∣ B * T * Y - A * X := by
  constructor
  · intro H
    have hz := dvd_mul_of_dvd_right H (-T)
    rw [reverseShift A B X Y P T Q h] at hz
    have hq := dvd_mul_of_dvd_right hr (A * X)
    exact (dvd_sub_left hq).mp hz
  · intro H
    have hz := dvd_mul_of_dvd_right H (-P)
    rw [reverseShift B A Y X T P Q (by rw [mul_comm, h])] at hz
    have hq := dvd_mul_of_dvd_right hr (B * Y)
    exact (dvd_sub_left hq).mp hz

theorem exactError (C A B U V P S Q : ℚ)
    (h : A * Q * C = A * P * U - B * V) (ht : P ^ 2 * S = Q + 1) :
    A ^ 2 * Q ^ 2 * (S * C ^ 2) =
      A ^ 2 * (Q + 1) * U ^ 2 - 2 * S * A * B * P * U * V + S * B ^ 2 * V ^ 2 := by
  rw [show A ^ 2 * Q ^ 2 * (S * C ^ 2) = S * (A * Q * C) ^ 2 by ring, h, ← ht]
  ring

theorem forwardResidue : ∀ a b v c : ZMod 3, a ≠ 0 → b ≠ 0 → v ≠ 0 →
    a * c = b * v → c ^ 2 = 1 := by decide

theorem reverseResidue (c : ZMod 3) :
    0 * c ^ 2 - 1 / 2 = 1 := by
  rw [zero_mul, zero_sub, neg_eq_iff_eq_neg, div_eq_iff (by decide : (2 : ZMod 3) ≠ 0)]
  decide

theorem shiftedDen (u v S t : ℚ) (hv : v ≠ 0) :
    S * (u / v) ^ 2 - t / 2 = (2 * S * u ^ 2 - t * v ^ 2) / (2 * v ^ 2) := by
  field_simp

theorem powerDen (Z R B : ℕ) (k : ℕ) (h : Z ∣ R * B ^ k) :
    2 * Z ^ 2 ∣ 2 * R ^ 2 * B ^ (2 * k) := by
  rw [mul_comm 2 k, pow_mul, mul_assoc, ← mul_pow]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd h _)

theorem offSupport (D B h E : ℕ) (hp : 0 < B) (hD : D ∣ B * (2 * h * E)) :
    D / Nat.gcd D B ∣ 2 * h * E := by
  have hg := Nat.gcd_pos_of_pos_right D hp
  have hc := Nat.coprime_div_gcd_div_gcd hg
  apply hc.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left D B), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right D B)]
  exact hD

theorem endpoint (u v : ℚ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ((u / v) ^ 2 + 1 / (4 * (u / v) ^ 2) - 1) / 4 =
      (2 * u ^ 2 - v ^ 2) ^ 2 / (16 * (u * v) ^ 2) := by
  field_simp
  ring

theorem cancelOverlap (u v d e z : ℕ) (hd : d = z * u) (he : e = z * v) :
    u * v ∣ d * e := by
  exact ⟨z ^ 2, by rw [hd, he]; ring⟩

#print axioms reverseShift
#print axioms reversedGcdInput
#print axioms exactError
#print axioms forwardResidue
#print axioms reverseResidue
#print axioms shiftedDen
#print axioms powerDen
#print axioms offSupport
#print axioms endpoint
#print axioms cancelOverlap
end A402459.RemainingDen
