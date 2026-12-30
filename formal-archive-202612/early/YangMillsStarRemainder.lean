import YangMillsStarRadial

namespace YangMillsStarRemainder
open Set
noncomputable section

def remainder (L A : ℝ → ℝ) (β x : ℝ) :=
  L (6*β) - L (β*(6-x)) - (β*A (6*β)/6)*(6*x-x^2/2)

private theorem slope (L A : ℝ → ℝ) (hL : ∀ t, HasDerivAt L (A t) t) (β x : ℝ) :
    HasDerivAt (remainder L A β) (β*A (β*(6-x))-(β*A (6*β)/6)*(6-x)) x := by
  have h₁ : HasDerivAt (fun y : ℝ => β*(6-y)) (-β) x := by
    simpa [Pi.sub_def,id_def] using (((hasDerivAt_const x (6:ℝ)).sub (hasDerivAt_id x)).const_mul β)
  have h₂ : HasDerivAt (fun y : ℝ => 6*y-y^2/2) (6-x) x := by
    convert (((hasDerivAt_id x).const_mul 6).sub (((hasDerivAt_id x).pow 2).div_const 2)) using 1
    all_goals first | rfl | simp
  have h := ((hasDerivAt_const x (L (6*β))).sub ((hL _).comp x h₁)).sub (h₂.const_mul (β*A (6*β)/6))
  convert h using 1
  all_goals first | rfl | ring

private theorem monotone_from_slope {f s : ℝ → ℝ} (hs : ∀ x, HasDerivAt f (s x) x) (b : ℝ)
    (hn : ∀ x ∈ Icc 0 b, 0 ≤ s x) : MonotoneOn f (Icc 0 b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
  · exact (continuous_iff_continuousAt.mpr fun x => (hs x).continuousAt).continuousOn
  · exact fun x _ => (hs x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hs x).deriv]
    exact hn x (interior_subset hx)

/-- Uniform positive lower coefficient for the nonlinear part of the
exact six-staple potential, including configurations with zero resultant. -/
theorem remainder_lower (L A : ℝ → ℝ) (hL : ∀ t, HasDerivAt L (A t) t)
    (ratio : ∀ x t : ℝ, 0 ≤ x → x ≤ t → 0 < t → A t*x ≤ A x*t)
    (qinc : MonotoneOn (fun t => t*(1-A t)) (Ici 0))
    (qupper : ∀ t : ℝ, 0 ≤ t → t*(1-A t) ≤ 3/2)
    {β d : ℝ} (hb : 3 ≤ β) (hd : 0 ≤ d) (h6 : d ≤ 6) :
    β*d^2/64 ≤ remainder L A β d := by
  have bp : 0 < β := by linarith
  have bt : 0 < 6*β := by positivity
  have hi := qupper _ bt.le
  have zero : remainder L A β 0 = 0 := by simp [remainder,mul_comm]
  have mon := monotone_from_slope (slope L A hL β) 6 (by
    intro x hx
    have hn : 0 ≤ 6-x := by linarith [hx.2]
    have ht : β*(6-x) ≤ 6*β := by nlinarith [mul_nonneg bp.le hx.1]
    have h := ratio _ _ (mul_nonneg bp.le hn) ht bt
    nlinarith)
  let k := (β-3/4)/12
  have approx x : HasDerivAt (fun y => remainder L A β y-k*y^2)
      ((β*A (β*(6-x))-(β*A (6*β)/6)*(6-x))-2*k*x) x := by
    convert (slope L A hL β x).sub (((hasDerivAt_id x).pow 2).const_mul k) using 1
    all_goals first | rfl | (simp; ring)
  have localMon := monotone_from_slope approx 3 (by
    intro x hx
    have hr : 3 ≤ 6-x := by linarith [hx.2]
    have ht : 0 ≤ β*(6-x) := mul_nonneg bp.le (by linarith)
    have ht' : β*(6-x) ≤ 6*β := by nlinarith [mul_nonneg bp.le hx.1]
    have hq := qinc ht bt.le ht'
    dsimp at hq
    have hcross : 4*(6-x)*(β*(A (6*β)-A (β*(6-x)))) ≤ x := by
      have hcap : 4*β*(1-A (6*β)) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hcap hx.1]
    have delta : β*(A (6*β)-A (β*(6-x))) ≤ x/12 := by
      by_cases h : 0 ≤ β*(A (6*β)-A (β*(6-x)))
      · nlinarith [mul_nonneg (sub_nonneg.mpr hr) h]
      · linarith [hx.1]
    have coef : β-1/4 ≤ β*A (6*β) := by nlinarith
    dsimp [k]
    nlinarith [mul_le_mul_of_nonneg_right coef hx.1])
  have hhalf := localMon (show (0:ℝ) ∈ Icc 0 3 by constructor <;> norm_num)
    (show d/2 ∈ Icc 0 3 by constructor <;> linarith) (by linarith : 0 ≤ d/2)
  dsimp only at hhalf
  rw [zero] at hhalf
  have hfull := mon (show d/2 ∈ Icc 0 6 by constructor <;> linarith) ⟨hd,h6⟩ (by linarith)
  dsimp [k] at hhalf
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg d)]

theorem loop_threshold {η β w d R : ℝ} (hb : 0 < β) (hw : η^2/(4*β) ≤ w)
    (hY : w ≤ 6*d-d^2/2) (hR : β*d^2/64 ≤ R) : η^4/(36864*β) ≤ R := by
  have h := (div_le_iff₀ (by positivity : 0 < 4*β)).mp hw
  have h₁ : η^2 ≤ 24*β*d := by nlinarith [mul_nonneg hb.le (sq_nonneg d)]
  have h₂ : 0 ≤ 24*β*d := (sq_nonneg η).trans h₁
  apply (div_le_iff₀ (by positivity : 0 < 36864*β)).mpr
  nlinarith [mul_self_le_mul_self (sq_nonneg η) h₁, mul_le_mul_of_nonneg_right hR hb.le]

end
end YangMillsStarRemainder
