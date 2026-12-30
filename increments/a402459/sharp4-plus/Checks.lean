import MixedFour

namespace SharpFourPlus.Checks

open DenseSquare SharpFour

-- Verify `dense_mixed` implies `dense_sharp` identically at `t1 = 0`
example {L y : ℕ} (hy : y ^ 2 < 3 ^ L) (hw : wt L (y ^ 2) = L)
    (h1 : wt1 ((L + 1) / 2) y = 0) :
    14 * L ≤ 13 * (support L y + 1) ^ 2 + 238 := by
  have h := dense_mixed hy hw
  rw [h1] at h
  omega

-- Verify concrete `wt_cross12` tightness: A = 1, B = 1, 2*1*1 = 2 (wt = 1 = 2*1*1 - 1*1)
example : wt 3 (2 * 1 * 1) + wt1 1 1 * wt1 1 1 = 2 * wt 1 1 * wt 1 1 := by decide
-- A = 1, B = 2, 2*1*2 = 4 = 11_3 (wt = 2 = 2*1*1 - 0)
example : wt 3 (2 * 1 * 2) + wt1 1 1 * wt1 1 2 = 2 * wt 1 1 * wt 1 2 := by decide

-- Verify `dense_mixed` gives `336 * L <= 299 * t^2 + 624 * t + 6024` (`t^2/L >= 1.1237`) when `2 * t1 >= t`
example {L y : ℕ} (hy : y ^ 2 < 3 ^ L) (hw : wt L (y ^ 2) = L)
    (hfrac : support L y ≤ 2 * wt1 ((L + 1) / 2) y) :
    336 * L ≤ 299 * support L y ^ 2 + 624 * support L y + 6024 := by
  have h := dense_mixed hy hw
  have hsq : support L y ^ 2 ≤ 4 * wt1 ((L + 1) / 2) y ^ 2 := by nlinarith only [hfrac]
  nlinarith only [h, hsq]

end SharpFourPlus.Checks
