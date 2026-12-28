import Mathlib

/-! Local identities for the irrational approximation and sparse multiple arguments.
The Subspace Theorem and the asymptotic dimension estimates are not formalized. -/
namespace A402459.SparseMultiple

theorem translated_top (x y a b i r : ℝ)
    (ha : a < 0) (hi : i < r) (h : x + y ≤ r * (a+b))
    (hx : i*a ≤ x) (hy : r*b ≤ y) : False := by
  nlinarith only [h, hx, hy, mul_neg_of_pos_of_neg (sub_pos.mpr hi) ha]

theorem common_part (q z t : ℤ) (ht : t ≤ q) (ht0 : 0 ≤ t) :
    |t - min q z| ≤ max 0 (t-z) + min (q-t) (max z 0) := by
  rw [abs_le]
  omega

/-- The overlap of C and W costs at most the smaller valuation. -/
theorem joint_loss (g c w z : ℕ) :
    let q := g + c
    let left := min c (q-z) + min w (z-q)
    let right := q-z + w
    left + (g+w-z) ≤ right ∧ right ≤ left + (g+w-z) + min c w := by
  dsimp
  omega

theorem exact_loss (g c w z : ℕ) (h : c = 0 ∨ w = 0) :
    min c (g+c-z) + min w (z-(g+c)) + (g+w-z) = g+c-z+w := by
  have hl := joint_loss g c w z
  dsimp at hl
  omega

theorem real_gain (a h k n i : ℝ) :
    n*a/2 - i*(a-h) - i*k + (n*a/2 - (n-i)*(a-h) - (n-i)*k) =
      n*(h-k) := by ring

theorem slice_count (j : ℕ) :
    2 * (∑ t ∈ Finset.range j, (t+1)) = j*(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem final_budget (u v b t loss overlap : ℝ)
    (hu : u = 1-overlap) (hv : v = t-overlap)
    (h : u+b-loss ≤ b+(u+v)/2) : 1 ≤ t+2*loss := by
  linarith

theorem quadratic_complement {R : Type*} [CommRing R] (x y : R) :
    6*(y-x)*(y+x) - (y-x)^2 - (y+x)^2 = 4*(y^2-2*x^2) := by ring

theorem irrational_discriminant : ¬ IsSquare (32 : ℤ) := by
  rintro ⟨z,hz⟩
  by_cases h : z ≤ -6
  · nlinarith
  by_cases k : 6 ≤ z
  · nlinarith
  have hl : -5 ≤ z := by omega
  have hu : z ≤ 5 := by omega
  nlinarith [mul_nonneg (show 0 ≤ 5-z by omega) (show 0 ≤ 5+z by omega)]

theorem complement_mod_three (x y r : ℕ)
    (hr : r % 3 = 1) (he : y^2 = x^2 + r) : x % 3 = 0 := by
  have hv := congrArg (fun t : ℕ => t % 3) he
  change y^2 % 3 = (x^2 + r) % 3 at hv
  rw [Nat.add_mod, hr, pow_two, pow_two, Nat.mul_mod y y, Nat.mul_mod x x] at hv
  have hx := Nat.mod_lt x (by decide : 0 < 3)
  have hy := Nat.mod_lt y (by decide : 0 < 3)
  interval_cases x % 3 <;> interval_cases y % 3 <;> norm_num at *

#print axioms translated_top
#print axioms common_part
#print axioms joint_loss
#print axioms exact_loss
#print axioms real_gain
#print axioms slice_count
#print axioms final_budget
#print axioms quadratic_complement
#print axioms irrational_discriminant
#print axioms complement_mod_three
end A402459.SparseMultiple
