import Mathlib

/-! Local algebra and inequalities used in the exact product argument. -/
namespace A402459.ExactProduct

theorem signedFactors (x y M N Q S : ℤ) (hm : M = x ^ 2) (hn : N = x * y)
    (hq : Q = 2 * (y ^ 2 - x ^ 2)) :
    4 * S * M + S * Q - 4 * S * N = 2 * S * (y - x) ^ 2 ∧
    4 * S * M + S * Q + 4 * S * N = 2 * S * (y + x) ^ 2 := by
  rw [hm, hn, hq]
  constructor <;> ring

theorem formalSum {R : Type} [CommRing R] (M N Q U T : R) :
    (4 * U * M + T * U * Q - 4 * T * N) + (4 * U * M + T * U * Q + 4 * T * N)
      - 2 * (T * U) * Q = 8 * U * M := by ring

theorem removeSecond (a b T U : ℤ) (h : 8 * U ∣ a + b + 2 * (T * U)) :
    U ∣ a + b - 2 * (T * U) := by
  have hh := dvd_trans (dvd_mul_left U 8) h
  rw [show a + b - 2 * (T * U) = a + b + 2 * (T * U) - (4 * T) * U by ring]
  exact dvd_sub hh (dvd_mul_left _ _)

theorem periodEight (z T : ℤ) (h : T ∣ z - 1) (ho : 2 ∣ z + 1) :
    8 * T ∣ z ^ 8 - 1 := by
  obtain ⟨a, ha⟩ := ho
  obtain ⟨b, hb⟩ := h
  have hz : z = 2 * a - 1 := by omega
  refine ⟨a * b * (2 * a ^ 2 - 2 * a + 1) *
    (8 * a ^ 4 - 16 * a ^ 3 + 12 * a ^ 2 - 4 * a + 1), ?_⟩
  rw [show z ^ 8 - 1 = (z - 1) * (z + 1) * (z ^ 2 + 1) * (z ^ 4 + 1) by ring]
  rw [hb, ha, hz]
  ring

theorem positiveResidue (a b S : ZMod 3) (ha : a = 2 * S)
    (hb : b = 2 * S) : a + b - 2 * S = 8 * S := by
  rw [ha, hb]
  have H : ∀ z : ZMod 3, 2 * z + 2 * z - 2 * z = 8 * z := by decide
  exact H S

theorem gridGap (u v D : ℤ) (h : D ∣ u - v) (hs : |u - v| < D) :
    u = v := by
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hbar : D ∣ |u - v| := by
    rcases le_total 0 (u - v) with ht | ht
    · rw [abs_of_nonneg ht]; exact h
    · rw [abs_of_nonpos ht]; exact dvd_neg.mpr h
  have hl := Int.le_of_dvd hp hbar
  omega

theorem halfDegree (k b D : ℤ)
    (h : |2 * k - b * D| < 1) : 2 * k = b * D := by
  rw [abs_lt] at h
  omega

theorem endRange (w D : ℤ) (n L E : ℤ) (hD : 0 < D) (h0 : 0 ≤ n)
    (hL : n ≤ L) (hE : E < L) (herr : |D * n - w * L| ≤ E) : 0 ≤ w ∧ w ≤ D := by
  rw [abs_le] at herr
  constructor
  · by_contra! hw
    have h' : w ≤ -1 := by omega
    nlinarith
  · by_contra! hw
    have h' : D + 1 ≤ w := by omega
    nlinarith

theorem orderCost (L n g D t r : ℕ) (hL : L = n * g) (hn : n ≤ t * g)
    (hg : g ≤ D) (hD : D ≤ 2 ^ r) : L ≤ t * 4 ^ r := by
  calc
    L ≤ (t * g) * g := by rw [hL]; exact Nat.mul_le_mul_right g hn
    _ = t * g ^ 2 := by ring
    _ ≤ t * (2 ^ r) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hg.trans hD) _)
    _ = t * 4 ^ r := by rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num

#print axioms signedFactors
#print axioms formalSum
#print axioms removeSecond
#print axioms periodEight
#print axioms positiveResidue
#print axioms gridGap
#print axioms halfDegree
#print axioms endRange
#print axioms orderCost
end A402459.ExactProduct
