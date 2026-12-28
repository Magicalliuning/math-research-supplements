import Mathlib

/-! Local algebra for the two shifts and a scaled version of the four-point test.
The cyclotomic interpolation and the dimension bounds remain on paper. -/
namespace A402459.RotationTransfer

theorem signBoth {R : Type} [CommRing R] (D e A B : R) (h : A = e * B)
    (he : e ^ 2 = 1) : D * A = D * e * B ∧ D * B = D * e * A := by
  rw [h]
  constructor
  · ring
  · linear_combination -D * B * he

theorem transferM {R : Type} [CommRing R] (D E H P R' A B M X Y S : R)
    (ha : A = X * M) (hb : D * E * Y * M = E * H * S * B) :
    D * E * (P * X + R' * Y) * M = D * E * P * A + E * R' * H * S * B := by
  rw [ha]
  linear_combination R' * hb

theorem transferN {R : Type} [CommRing R] (D E H P R' A B N X Y S : R)
    (ha : D * E * X * N = E * H * S * A) (hb : B = Y * N) :
    D * E * (P * X + R' * Y) * N = E * P * H * S * A + D * E * R' * B := by
  rw [hb]
  linear_combination P * ha

theorem sumSqDiv (T U a b : ℤ) (hprod : a * b = (T * U) ^ 2)
    (h : T ∣ b - a) : T ^ 2 ∣ (a + b) ^ 2 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c ^ 2 + 4 * U ^ 2, ?_⟩
  rw [show (a + b) ^ 2 = (b - a) ^ 2 + 4 * (a * b) by ring, hc, hprod]
  ring

theorem commonDenSq (c W B J : ℤ) (hw : W ∣ c * B ^ 2) (hj : c * B ∣ J) :
    c * W ∣ J ^ 2 := by
  obtain ⟨z, hz⟩ := hw
  obtain ⟨k, hk⟩ := hj
  refine ⟨z * k ^ 2, ?_⟩
  rw [hk]
  linear_combination c * k ^ 2 * hz

theorem affineStep {R : Type} [CommRing R] (B t : R) (h : B ^ 2 * t = 0) (k : ℕ) :
    (1 + B) ^ k * t = t + k * (B * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, Nat.cast_succ]
    linear_combination (k : R) * h

theorem smallMultiple (q t : ℤ) (h : q ∣ t) (hr : -q < t) (hl : t < q) : t = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with ht | ht
  · have hh := Int.le_of_dvd (by omega : 0 < -t) (dvd_neg.mpr h)
    omega
  · have hh := Int.le_of_dvd ht h
    omega

theorem sameStep (q d x y : ℤ) (hd : 2 * |d| ≤ q)
    (hx : 0 < x ∧ 2 * x ≤ q) (hy : 0 < y ∧ 2 * y ≤ q)
    (h : q ∣ y - x - d) : y - x = d := by
  have h1 := le_abs_self d
  have h2 := neg_le_abs d
  have h3 := smallMultiple q (y - x - d) h (by omega) (by omega)
  omega

theorem fourPoints (q d x y z w : ℤ) (hd : 2 * |d| ≤ q) (hf : q < 6 * |d|)
    (hx : 0 < x ∧ 2 * x ≤ q) (hy : 0 < y ∧ 2 * y ≤ q)
    (hz : 0 < z ∧ 2 * z ≤ q) (hw : 0 < w ∧ 2 * w ≤ q)
    (h1 : q ∣ y - x - d) (h2 : q ∣ z - y - d) (h3 : q ∣ w - z - d) : False := by
  have hxy := sameStep q d x y hd hx hy h1
  have hyz := sameStep q d y z hd hy hz h2
  have hzw := sameStep q d z w hd hz hw h3
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h] at hf
    omega
  · rw [abs_of_nonpos h] at hf
    omega

#print axioms signBoth
#print axioms transferM
#print axioms transferN
#print axioms sumSqDiv
#print axioms commonDenSq
#print axioms affineStep
#print axioms smallMultiple
#print axioms sameStep
#print axioms fourPoints
end A402459.RotationTransfer
