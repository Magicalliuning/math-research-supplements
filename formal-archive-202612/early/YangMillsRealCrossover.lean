import YangMillsRealTilt

namespace YangMillsRealCrossover
open Set
noncomputable section

/-- Quadratic-form bound for a bounded, centered magnetic insertion on a
positive reversible transfer with complement gap γ. b is the norm of the
component perpendicular to constants; v bounds the exponential remainder. -/
theorem tilted_rayleigh {γ u b v : ℝ} (hg : 0 < γ) (hu : |u| ≤ γ/2) :
    1-γ*b^2+|u| * (2*b+b^2)+v*u^2 ≤ 1+(2/γ+v)*u^2 := by
  have h := mul_le_mul_of_nonneg_right hu (sq_nonneg b)
  have k := sq_nonneg (γ*b-2*|u|)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)] at hu
  have hab : |u|^2 = u^2 := sq_abs u
  field_simp [hg.ne']
  nlinarith [mul_le_mul_of_nonneg_left h hg.le]

/-- The physical pressure is convex and vanishes at zero. Its lower
secant at one point and its upper secant at a smaller point bracket any
intermediate local reading. -/
theorem crosses {r s a : ℝ} (h : r ≤ s) (hr : 0 < r) (hs : 0 < s)
    (p f : ℝ → ℝ) (cont : ContinuousOn f (Icc r s))
    (lo : f r*r ≤ p (2*r)-p r) (nonneg : 0 ≤ p r)
    (small : p (2*r) ≤ a*r) (hi : p s ≤ s*f s) (large : a*s ≤ p s) :
    ∃ x ∈ Icc r s, f x = a := by
  have h1 : f r ≤ a := (le_of_mul_le_mul_right (by linarith : f r*r ≤ a*r) hr)
  have h2 : a ≤ f s := (le_of_mul_le_mul_right (by linarith : a*s ≤ f s*s) hs)
  exact intermediate_value_Icc h cont ⟨h1,h2⟩

end
end YangMillsRealCrossover
