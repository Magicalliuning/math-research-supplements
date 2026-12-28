import Std

/-- After subtracting 8 times the integer part, the four floor sums have
values a+b, 3a, 2b and 4a. In every admissible residue class two tie for least. -/
theorem two_floor_sums_attain_the_minimum
    (a b : Int) (ha : 0 ≤ a ∧ a < 2) (hb : 0 ≤ b ∧ b < 3)
    (hcross : 3 * a < 2 * (b + 1)) :
    (3 * a = 4 * a ∧ 3 * a ≤ a + b ∧ 3 * a ≤ 2 * b) ∨
    (a + b = 2 * b ∧ a + b ≤ 3 * a ∧ a + b ≤ 4 * a) ∨
    (a + b = 3 * a ∧ a + b ≤ 2 * b ∧ a + b ≤ 4 * a) := by
  omega

#print axioms two_floor_sums_attain_the_minimum
