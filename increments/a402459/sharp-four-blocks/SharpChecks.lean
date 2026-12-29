import SharpShift

namespace SharpFour

open DenseSquare

-- Boundary and regression checks on small words and parameter comparisons.
example : 14 * 4900 > 13 * 72 ^ 2 + 238 := by decide
example : 18 * 4900 ≤ 17 * 72 ^ 2 + 234 := by decide
example : 28 * 4900 > 13 * 102 ^ 2 + 476 := by decide

-- Sanity check: wt1 + wt2 = wt
example : wt1 6 123 = 3 ∧ wt2 6 123 = 1 ∧ wt 6 123 = 4 := by decide
example : wt1 1 0 = 0 ∧ wt2 1 0 = 0 := by decide

-- Word length 2: x = 0, w = [0, 0], y = 2, y^2 = 4 = 11_3.
example : 14 * 2 ≤ 13 * (support 2 2 + 1) ^ 2 + 238 :=
  (long_word_sharp (w := [0, 0]) (y := 2) (by decide) (by decide)).2.1

-- Non-square digit check: y = 7 = 21_3, y^2 = 49 = 1211_3 (all 4 digits nonzero).
example : 14 * 4 ≤ 13 * (support 4 7 + 1) ^ 2 + 238 :=
  (dense_sharp (L := 4) (y := 7) (by decide) (by decide)).2

-- Binary root check: y = 4 = 11_3, y^2 = 16 = 121_3 (all 3 digits nonzero, wt2 = 0).
example : 28 * 3 ≤ 13 * (support 3 4 + 1) ^ 2 + 476 :=
  (dense_binary (L := 3) (y := 4) (by decide) (by decide) (by decide)).2

-- Digit-type check on y = 4 = 11_3, y^2 = 16 = 121_3.
example : 2 * 3 + wt1 2 4 ^ 2 ≤ 2 * support 3 4 ^ 2 + wt1 2 4 + 2 * wt2 2 4 :=
  dense_digit_type (L := 3) (y := 4) (by decide) (by decide)

-- Verify core_opt handles an asymmetric nonzero case cleanly.
example : (12 : ℤ) * 10 * 10 ^ 2 + 4 * 10 ^ 2 ≤ 3 * (10 ^ 2) ^ 2 :=
  core_opt (a := 4) (b := 1) (c := 2) (d := 3) (S := 10) (M := 10)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end SharpFour
