import Mathlib

/- Local algebra in the joint 3-adic lifting argument.
   The analytic counting argument and H1 are not formalized here. -/
namespace A402459.Lift

section
variable {R : Type*} [CommRing R]

def pairDen (x z : R) := x * z * (x + z)

/-- Uniqueness in any fixed unit square-root branch. -/
theorem same_branch {x z : R} (hs : x ^ 2 = z ^ 2) (hu : IsUnit (x + z)) :
    x = z := by
  have hh : (x - z) * (x + z) = 0 := by linear_combination hs
  apply sub_eq_zero.mp
  exact hu.mul_left_cancel (by simpa only [mul_zero] using (mul_comm (x + z) (x - z)).trans hh)

/-- A first derivative gives the exact lift across a square-zero increment. -/
theorem first_order {x t q a : R} (hq : q ^ 2 = 0) (hi : 2 * x * t = 1) :
    (x + q * a * t) ^ 2 = x ^ 2 + q * a := by
  linear_combination q * a * hi + (a ^ 2 * t ^ 2) * hq

/-- Clearing the denominators of twice the derivative difference. -/
theorem slope_difference {x z y v c g h u w : R}
    (hy : v ^ 2 - y ^ 2 = c * (z ^ 2 - x ^ 2))
    (hg : g * x * y = u * y + c * w * x)
    (hh : h * z * v = u * v + c * w * z) :
    (g - h) * pairDen x z * pairDen y v =
      (z ^ 2 - x ^ 2) * (u * pairDen y v + c ^ 2 * w * pairDen x z) := by
  unfold pairDen
  linear_combination z * v * (x + z) * (y + v) * hg -
    x * y * (x + z) * (y + v) * hh + c * w * x * z * (x + z) * hy

def bracket (x z t y v r c : R) :=
  x * (x + z + t) * pairDen y r * (v + r) -
    c * y * (z + t) * (y + v + r) * pairDen x t

/-- The secant ratio still separates when the two derivative terms cancel. -/
theorem secant_difference {x z t y v r c : R}
    (hy : v ^ 2 - r ^ 2 = c * (z ^ 2 - t ^ 2)) :
    (pairDen x z * pairDen y r - pairDen x t * pairDen y v) * (v + r) =
      (z - t) * bracket x z t y v r c := by
  unfold bracket pairDen
  linear_combination -x * t * (x + t) * y * (y + v + r) * hy

theorem factors {x y : R} :
    (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring

end

/-- On each fixed mod-9 input class the bracket has valuation exactly one. -/
theorem bracket_mod_nine {x y : ZMod 9} (hx : 3 * x = 3) (hy : 3 * y = 3) :
    bracket x x x y y y 0 = 3 := by
  calc
    _ = 12 * x ^ 2 * y ^ 4 := by unfold bracket pairDen; ring
    _ = 3 * x ^ 2 * y ^ 4 := by rw [show (12 : ZMod 9) = 3 by decide]
    _ = 3 := by
      linear_combination ((x + 1) * y ^ 4) * hx +
        (y ^ 3 + y ^ 2 + y + 1) * hy

/-- A shared middle block is preserved by both sum and difference
    when the two carries from below agree. Inputs are lower residues. -/
theorem two_carries {u v i j B : ℤ} (hB : 0 < B)
    (hu : 0 ≤ u) (hu' : u < B) (hv : 0 ≤ v) (hv' : v < B)
    (hi : 0 ≤ i) (hi' : i < B) (hj : 0 ≤ j) (hj' : j < B)
    (hs : u + v ≥ B ↔ i + j ≥ B) (hd : v < u ↔ j < i) :
    (∃ k : ℤ, k ≤ u + v ∧ u + v < k + B ∧ k ≤ i + j ∧ i + j < k + B ∧
       (k = 0 ∨ k = B)) ∧
    (∃ k : ℤ, k ≤ v - u ∧ v - u < k + B ∧ k ≤ j - i ∧ j - i < k + B ∧
       (k = 0 ∨ k = -B)) := by
  constructor
  · by_cases h : u + v ≥ B
    · exact ⟨B, by omega⟩
    · exact ⟨0, by omega⟩
  · by_cases h : v < u
    · exact ⟨-B, by omega⟩
    · exact ⟨0, by omega⟩

#print axioms same_branch
#print axioms first_order
#print axioms slope_difference
#print axioms secant_difference
#print axioms bracket_mod_nine
#print axioms factors
#print axioms two_carries
end A402459.Lift
