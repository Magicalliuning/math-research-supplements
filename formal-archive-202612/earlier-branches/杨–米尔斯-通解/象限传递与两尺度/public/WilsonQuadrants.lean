import Mathlib

/-!
Finite parts of a four-quadrant calculation. The spaces of the two wings
may differ. No field-limit argument is asserted by this file.
-/
namespace WilsonQuadrants

open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

def pair (X K : I → J → ℝ) (a b : I) : ℝ := ∑ c, X a c * K b c

/-- Reflection across the time wall. -/
theorem sameWing (X Y K : I → J → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, X a c * K b c * Y a d * K b d =
    ∑ a, ∑ b, pair X K a b * pair Y K a b := by
  simp only [pair, Finset.sum_mul_sum, mul_assoc]

/-- Insertion and its image in the opposite quadrant. -/
theorem oppositeWing (X K : I → J → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, X a c * K b c * X b d * K a d =
    ∑ a, ∑ b, pair X K a b * pair X K b a := by
  simp only [pair, Finset.sum_mul_sum, mul_assoc]

/-- The balanced singular basis matrix dominates the opposite-quadrant
trace, with the precise defect. Here u i is the square root of a singular value. -/
theorem midpoint (u : I → ℝ) (x : I → I → ℝ) :
    (∑ i, ∑ j, (x i j * (u j)^2) * (x j i * (u i)^2)) +
    (∑ i, ∑ j, (u i * u j * (x i j - x j i))^2 / 2) =
    ∑ i, ∑ j, (u i * u j * x i j)^2 := by
  let f := fun i j => (u i * u j * x i j)^2
  have swap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, (f i j + f j i) / 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      ring
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, swap]
      change ((∑ i, ∑ j, f i j) + ∑ i, ∑ j, f i j) / 2 = ∑ i, ∑ j, f i j
      ring

/-- No lower singular-value cutoff is assumed in the midpoint tail bound. -/
theorem ratioTail (a b x d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a ≤ d*b ∨ b ≤ d*a) :
    a*b*x^2 ≤ d*((a*x)^2 + (b*x)^2) := by
  rcases h with h|h
  · nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ b*x^2 by positivity),
      show 0 ≤ d*(a*x)^2 by positivity]
  · nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ a*x^2 by positivity),
      show 0 ≤ d*(b*x)^2 by positivity]

noncomputable def balanced (a b v : ℝ) : ℝ := 2*a*b*v/(a^2+b^2)

theorem sylvester (a b v : ℝ) :
    (a^2+b^2)*balanced a b v = 2*a*b*v := by
  by_cases h : a^2+b^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    rw [h, ha]
    ring
  unfold balanced
  field_simp

theorem contractive (a b v : ℝ) : |balanced a b v| ≤ |v| := by
  by_cases h : a^2+b^2 = 0
  · simp [balanced,h]
  have hpos : 0 < a^2+b^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [balanced, abs_div, abs_of_pos hpos, abs_mul, div_le_iff₀ hpos, mul_comm |v|]
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by nlinarith [sq_nonneg (a+b)], by nlinarith [sq_nonneg (a-b)]⟩)
    (abs_nonneg _)

/-- On a finite pair index set, w is the sum of squared singular values and
y is the minimum-norm solution. This states sharpness, including null modes. -/
theorem variational (w y : I → ℝ) (h : ∀ i, w i = 0 → y i = 0)
    (C : ℝ) (hc : 0 ≤ C) :
    (∀ z : I → ℝ, (∑ i, w i*y i*z i)^2 ≤ C * ∑ i, (w i*z i)^2) ↔
    ∑ i, (y i)^2 ≤ C := by
  constructor
  · intro p
    let z := fun i => y i / w i
    have hz (i : I) : w i * z i = y i := by
      by_cases hw : w i = 0
      · simp [hw, h i hw]
      dsimp [z]
      field_simp
    have hzy (i : I) : w i * y i * z i = (y i)^2 := by
      calc
        _ = y i * (w i*z i) := by ring
        _ = _ := by rw [hz, sq]
    have hp := p z
    simp only [hzy, hz] at hp
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (lt_of_le_of_lt hc hn)]
  · intro hy z
    have hzy (i : I) : w i * y i * z i = y i * (w i*z i) := by ring
    simp only [hzy]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (fun i => w i*z i)).trans
      (mul_le_mul_of_nonneg_right hy (by positivity))

end WilsonQuadrants

#print axioms WilsonQuadrants.sameWing
#print axioms WilsonQuadrants.oppositeWing
#print axioms WilsonQuadrants.midpoint
#print axioms WilsonQuadrants.ratioTail
#print axioms WilsonQuadrants.sylvester
#print axioms WilsonQuadrants.contractive
#print axioms WilsonQuadrants.variational
