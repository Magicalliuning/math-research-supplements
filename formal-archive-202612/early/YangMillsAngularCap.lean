import Mathlib

namespace YangMillsAngularCap
noncomputable section

/-- For a spatial momentum with length r>0 under a uniform rotation in three
dimensions, the first coordinate is uniform on [-r,r]. This is the resulting
fraction satisfying 1<E+x<3 and E-x<δ, when r≤E. -/
def fraction (E r δ : ℝ) : ℝ :=
  max 0 (min r (3-E) - max (-r) (max (1-E) (E-δ))) / (2*r)

theorem fraction_le {E r δ : ℝ} (hr : 0 < r) (hcone : r ≤ E)
    (hδ : 0 < δ) (h1 : δ < 1) : fraction E r δ ≤ δ/(1+δ) := by
  let B := min r (3-E) - max (-r) (max (1-E) (E-δ))
  have hu : min r (3-E) ≤ r := min_le_left .. 
  have hl : max (1-E) (E-δ) ≤ max (-r) (max (1-E) (E-δ)) := le_max_right ..
  have hl1 := (le_max_left (1-E) (E-δ)).trans hl
  have hl2 := (le_max_right (1-E) (E-δ)).trans hl
  have w1 : B ≤ δ := by dsimp [B]; linarith
  have w2 : B ≤ r-(1-δ)/2 := by dsimp [B]; linarith
  have hd : 0 < 1+δ := by linarith
  unfold fraction
  change max 0 B / (2*r) ≤ δ/(1+δ)
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  rcases le_total B 0 with h|h
  · rw [max_eq_left h,zero_mul]; positivity
  rw [max_eq_right h]
  by_cases hrad : 1+δ ≤ 2*r
  · nlinarith [mul_le_mul_of_nonneg_right w1 hd.le,mul_le_mul_of_nonneg_right hrad hδ.le]
  · have prod := mul_nonneg (show 0 ≤ 1-δ by linarith) (show 0 ≤ 1+δ-2*r by linarith)
    nlinarith [mul_le_mul_of_nonneg_right w2 hd.le]

theorem sharp {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    fraction ((1+δ)/2) ((1+δ)/2) δ = δ/(1+δ) := by
  let r := (1+δ)/2
  have h : r ≤ 3-r := by dsimp [r]; linarith
  have k : 1-r = r-δ := by dsimp [r]; ring
  have z : -r ≤ r-δ := by dsimp [r]; linarith
  have b : r-(r-δ)=δ := by ring
  change max 0 (min r (3-r)-max (-r) (max (1-r) (r-δ)))/(2*r) = _
  rw [min_eq_left h,k,max_self,max_eq_right z,b,max_eq_right hd.le]
  unfold r; ring_nf

end
end YangMillsAngularCap
