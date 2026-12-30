import Mathlib

namespace ShearColumn
open Finset

/-- With negative nonconstant Fourier coefficients -a, a symmetric shift
    is controlled by the increment based at frequency zero. -/
theorem shift_defect {ι : Type*} (s : Finset ι)
    (a u z : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i * (Real.cos (u i + z i) + Real.cos (u i - z i) - 2 * Real.cos (u i))
      ≤ 2 * ∑ i ∈ s, a i * (1 - Real.cos (z i)) := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [Real.cos_add, Real.cos_sub]
  have hp := mul_nonneg (ha i hi) (mul_nonneg
    (sub_nonneg.mpr (Real.cos_le_one (z i)))
    (show 0 ≤ 1 + Real.cos (u i) by linarith [Real.neg_one_le_cos (u i)]))
  linarith

/-- Nonnegative excess above a smooth reference plus the lower-bound slack.
    givens are F, F+, F-, F(z), F(0) and corresponding reference values. -/
theorem shift_envelope (f fp fm fz fo g gp gm gz go err w : ℝ)
    (h : 2*f - fp - fm ≤ 2*(fz - fo))
    (h0 : go ≤ fo + err)
    (hp : gp ≤ g + w) (hm : gm ≤ g + w) (hz : gz ≤ go + w) :
    f - g + err ≤
      ((fp - gp + err) + (fm - gm + err))/2 + (fz - gz + err) + 2*w := by
  linarith

/-- The sum over distant blocks controls at least one separated
    normalized pair, with the contact contribution retained. -/
theorem separated_ratio (tail core red blue cross scale : ℝ)
    (ht : 0 < tail) (hc : 0 ≤ core) (hr : 0 < red) (hb : 0 < blue)
    (hs : 0 < scale) (hx : tail ≤ scale * cross)
    (hm : red * blue ≤ (core + tail)^2) :
    tail / (scale * (core + tail)) ≤ cross / Real.sqrt (red * blue) := by
  have hc' : 0 < core + tail := by linarith
  have hx' : 0 < cross := pos_of_mul_pos_right (ht.trans_le hx) hs.le
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_sq hc'.le] at hh
  calc
    _ ≤ (scale * cross) * (core + tail) := mul_le_mul hx hh (by positivity) (by positivity)
    _ = _ := by ring

end ShearColumn
#print axioms ShearColumn.shift_defect
#print axioms ShearColumn.shift_envelope
#print axioms ShearColumn.separated_ratio
