import TailBounds
namespace V13.Shell

def reaches (b w x y : ℝ) :=
  0 < w ∧ 0 ≤ y ∧ y*b ≤ x*w ∧ y*(1-b) ≤ (1-x)*w

theorem bend {b r : ℝ} (step : r ≤ b) (a : test46 b r) (c : test51 b r)
    (d : test56 b r) (e : test84 b r) :
    0 < r-b^2 ∧ (reaches b (Real.sqrt (r-b^2)) (520/1000) (440/1000) ∨
      reaches b (Real.sqrt (r-b^2)) (712/1000) (309/1000)) := by
  unfold test46 at a
  unfold test51 at c
  unfold test56 at d
  unfold test84 at e
  have lb : 46/100 ≤ b := by linarith only [a,step]
  have ub : b ≤ 84/100 := by linarith only [e,step]
  rcases le_total b (56/100) with low|high
  · have pos := mul_nonneg (sub_nonneg.mpr lb) (sub_nonneg.mpr low)
    have nz : 0 < r-b^2 := by linarith only [c,pos,lb,low]
    have w := Real.sqrt_pos.mpr nz
    have eq := Real.sq_sqrt nz.le
    refine ⟨nz,.inl ⟨w,by norm_num,?_,?_⟩⟩
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,eq]
      linarith only [c,pos,lb,low]
    · apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) w.le)
      rw [mul_pow,mul_pow,eq]
      linarith only [c,pos,lb,low]
  have pos := mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr ub)
  have nz : 0 < r-b^2 := by linarith only [e,pos,high,ub]
  have w := Real.sqrt_pos.mpr nz
  have eq := Real.sq_sqrt nz.le
  refine ⟨nz,.inr ⟨w,by norm_num,?_,?_⟩⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,eq]
    linarith only [e,pos,high,ub]
  · apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) w.le)
    rw [mul_pow,mul_pow,eq]
    linarith only [d,pos,high,ub]

end V13.Shell
