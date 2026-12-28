import Mathlib

/-! Local checks for the six-term argument. No claim of a Lean proof of H1. -/
namespace A402459.SixTerms

theorem triangleCover (L i j : ℤ) (hi : 0 < i) (hij : i ≤ j) (hj : j < L) :
    ((L ∣ i + j) → i + j = L) ∧
    ((L ∣ j - 2 * i) → j = 2 * i) := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have h₁ := Int.le_of_dvd (show 0 < i + j by omega) hd
    by_contra! h
    have h₂ := Int.le_of_dvd (show 0 < i + j - L by omega) (dvd_sub hd (dvd_refl L))
    omega
  · rcases lt_trichotomy (j - 2 * i) 0 with h | h | h
    · have := Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hd)
      omega
    · omega
    · have := Int.le_of_dvd h hd
      omega

theorem highCenter (L i j : ℤ) (hi : 0 ≤ i) (hij : i < j) (hj : j < L)
    (hd : L ∣ 2 * j - i) : i = 2 * j - L := by
  have h₁ := Int.le_of_dvd (show 0 < 2 * j - i by omega) hd
  by_contra! h
  have h₂ := Int.le_of_dvd (show 0 < 2 * j - i - L by omega) (dvd_sub hd (dvd_refl L))
  omega

theorem posFold (a b W h s e r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : a + b ≤ W)
    (hr : r < a + 1) (hs : s ≤ max (2 * a) (2 * b + r) + 1)
    (he : e < 2 * a + s) (hh : 2 * h = e + s) : h < 3 * W + 2 := by
  rcases max_choice (2 * a) (2 * b + r) with h' | h' <;> rw [h'] at hs <;> linarith

theorem negFold (a b W h s e r : ℝ) (hb : 0 ≤ b)
    (hw : a + b ≤ W) (hr : r < a + 1) (hs : min s e < 2 * a + r + 1)
    (he : e < max (2 * a + r) (2 * b + s) + 1) (hh : h ≤ e) : h < 3 * W + 3 := by
  rcases min_choice s e with h' | h' <;> rw [h'] at hs
  · rcases max_choice (2 * a + r) (2 * b + s) with h'' | h'' <;> rw [h''] at he <;> linarith
  · linarith

theorem mixedMargin (a b W h k : ℝ) (ha : 0 ≤ a) (hw : a + b ≤ W)
    (hh : 3 * W + 12 < h) (hk : h / 2 - a + b < k) :
    b / 2 + 2 < k - 2 * b - 4 := by linarith

theorem cancelMiddle (X Y : ℤ) :
    (X + Y - 2) * (X + 2) = X ^ 2 + 2 * Y + X * Y - 4 := by ring

theorem twoGaps (p q r k b : ℝ) (hk : p + q + r = k)
    (hp : p ≤ b + 2) (hq : q ≤ b + 2) (hr : r ≤ b + 2)
    (hb : b / 2 + 2 < k - 2 * b - 4) :
    k - 2 * b - 4 ≤ min (k + p - r) k - max (2 * p) (p + q) ∧
    b + 4 < k + min (2 * p) (p + q) - max (k + p - r) k := by
  constructor
  · rcases min_choice (k + p - r) k with h₁ | h₁ <;>
      rcases max_choice (2 * p) (p + q) with h₂ | h₂ <;> rw [h₁, h₂] <;> linarith
  · rcases min_choice (2 * p) (p + q) with h₁ | h₁ <;>
      rcases max_choice (k + p - r) k with h₂ | h₂ <;> rw [h₁, h₂] <;> linarith

theorem equalEndpoints (L a b : ℤ)
    (ha : L ∣ 2 * a) (hs : L ∣ a + b) : L ∣ a - b := by
  rw [show a - b = 2 * a - (a + b) by ring]
  exact dvd_sub ha hs

theorem twistedProduct (x y A B S T J s : ℤ) :
    A * B * (x - s * J * y) =
      (A * T - s * J * B * S) * x ^ 2 * y -
      (A - S * x ^ 2) * (s * J * B * y) + (B - T * x * y) * (A * x) := by
  ring

theorem halfDenom (x y R Z s : ℤ)
    (hd : Z ^ 2 - 1 ∣ R * (x - s * Z * y)) :
    Z ^ 2 - 1 ∣ R * (Z * x - s * y) := by
  rw [show R * (Z * x - s * y) =
    Z * (R * (x - s * Z * y)) + (Z ^ 2 - 1) * (R * s * y) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hd Z) (dvd_mul_right _ _)

theorem rootProduct (Z c b s : ℚ) (hs : s ^ 2 = 1) :
    (Z * c + s * b) * (Z * b + s * c) =
       Z ^ 2 * c * b + s * Z * (c ^ 2 + b ^ 2) + c * b := by
  linear_combination c * b * hs

theorem clipped (W h k w a b : ℝ) (hh : 3 * W + 12 < h)
    (hk : k ≤ W) (hw : w ≤ W + 2) (hclip : a + b ≤ w - k) :
    2 * W + 10 < h - k - min a b := by
  linarith [min_le_left a b, min_le_right a b]

#print axioms triangleCover
#print axioms highCenter
#print axioms posFold
#print axioms negFold
#print axioms mixedMargin
#print axioms cancelMiddle
#print axioms twoGaps
#print axioms equalEndpoints
#print axioms twistedProduct
#print axioms halfDenom
#print axioms rootProduct
#print axioms clipped

end A402459.SixTerms
