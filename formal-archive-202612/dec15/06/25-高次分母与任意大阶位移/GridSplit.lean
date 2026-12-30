import Mathlib

/-! Arithmetic fragments of the finite difference and grid arguments.
No formal assertion about the full word or about the growth estimate. -/
namespace A402459.GridSplit

theorem arcInequality (u : ℝ) (hl : -(1/20) ≤ u) (hu : u ≤ 1) :
    u ^ 2 ≤ u + 1/16 := by
  nlinarith [mul_nonneg (show 0 ≤ u + 1/20 by linarith) (sub_nonneg.mpr hu)]

theorem correlation (x b : ℝ) (h : x ≤ x / 2 + 2 * b) : x / 4 ≤ b := by
  linarith

theorem periodLock (err : ℝ) (j : ℕ) (hj : 0 < j)
    (h : (3 : ℝ) ^ j * err = err) : err = 0 := by
  have hp : 1 < (3 : ℝ) ^ j := one_lt_pow₀ (by norm_num) (by omega)
  have hm : ((3 : ℝ) ^ j - 1) * err = 0 := by linarith
  exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt (sub_pos.mpr hp))

theorem lowerPower (B J h q : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hs : q ∣ h * B ^ d) (hj : h * B ∣ J) : q ∣ J ^ d := by
  have ht : h ∣ h ^ d := by
    exact dvd_pow_self _ (by omega)
  apply dvd_trans hs
  apply dvd_trans _ (pow_dvd_pow_of_dvd hj d)
  rw [mul_pow]
  obtain ⟨z, hz⟩ := ht
  exact ⟨z, by rw [hz]; ring⟩

theorem mixedRoot (d e M N Q : ℚ) (hm : 4 * M = d ^ 2 + e ^ 2 - Q)
    (hn : 4 * N = e ^ 2 - d ^ 2) :
    4 * (M - N) = 2 * d ^ 2 - Q ∧ 4 * (M + N) = 2 * e ^ 2 - Q := by
  constructor <;> linarith

theorem rootRemoval {S : Type} [CommRing S] (D K P W Z : S)
    (hD : D = P * K) (hw : W = Z * P ^ 2) : D ^ 2 * Z = W * K ^ 2 := by
  rw [hD, hw]
  ring

theorem rootPair {S : Type} [CommRing S] (D c wa wb a b t : S)
    (ha : wa = D ^ 2 * c * (a - 1)) (hb : wb = D ^ 2 * c * (b - 1))
    (ht : (a - b) * t = D) : (wa - wb) * t = D ^ 3 * c := by
  rw [ha, hb]
  linear_combination D ^ 2 * c * ht

theorem twoConstants {S : Type} [CommRing S] (u v : S) (h : 4 * u * v = 1) :
    (2 * (u + v)) ^ 2 - (2 * (v - u)) ^ 2 = 4 := by
  linear_combination 4 * h

theorem threePower (q D X : ℤ) (hq : q ∣ 4 * D ^ 3) (hx : 4 * D ∣ X) :
    q ∣ X ^ 3 := by
  apply dvd_trans hq
  apply dvd_trans _ (pow_dvd_pow_of_dvd hx 3)
  exact ⟨16, by ring⟩

theorem halfPower (q B X : ℤ) (hq : q ∣ 8 * B ^ 2) (hx : 8 * B ∣ X) :
    q ∣ X ^ 2 := by
  apply dvd_trans hq
  apply dvd_trans _ (pow_dvd_pow_of_dvd hx 2)
  exact ⟨8, by ring⟩

theorem reducedFactor (P d e T x : ℕ) (h : P ∣ 2 * d * e) (h' : P ∣ T * x * d) :
    P ∣ d * Nat.gcd (2 * e) (T * x) := by
  rw [← Nat.gcd_mul_left]
  apply Nat.dvd_gcd
  · rwa [show d * (2 * e) = 2 * d * e by ring]
  · rwa [show d * (T * x) = T * x * d by ring]

theorem oddLength (L D s m t u : ℕ) (hl : L = m * D + s)
    (hd : D = 2 * t) (hs : s = 2 * u) : 2 ∣ L := by
  exact ⟨m * t + u, by rw [hl, hd, hs]; ring⟩

#print axioms arcInequality
#print axioms correlation
#print axioms periodLock
#print axioms lowerPower
#print axioms mixedRoot
#print axioms rootRemoval
#print axioms rootPair
#print axioms twoConstants
#print axioms threePower
#print axioms halfPower
#print axioms reducedFactor
#print axioms oddLength
end A402459.GridSplit
