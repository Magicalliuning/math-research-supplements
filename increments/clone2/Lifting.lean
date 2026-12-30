import Ladder

/-! An interval of fourth-degree tests is transported to degree six. -/
noncomputable section
namespace Clone2.Quartic

theorem shrink {s x r : ℝ} (hs : 5197/1000 ≤ s) (hl : -2 ≤ x) (hu : x ≤ 2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/(s-2)) :
    (remn s x (refineAt s x r 1))^2 ≤ 1/4 := by
  have hp : 2 < s := by linarith
  have hd : 0 < s-2 := sub_pos.mpr hp
  rw [le_div_iff₀ hd] at hr'
  have hmin : -(s/4) ≤ remn s x r := by
    have h : 4 ≤ (s/4)*(s-2) := by nlinarith
    have h' : 4*r ≤ s/4 := by
      apply (mul_le_mul_iff_left₀ hd).mp
      linarith
    unfold remn
    nlinarith only [h',hr',mul_le_mul_of_nonneg_left hl hr]
  have hmax : remn s x r ≤ s/4 := by
    unfold remn
    linarith only [hs,mul_nonneg hr (by linarith : 0 ≤ s-x)]
  have ha : remn s x r ^ 2 ≤ (s/4)^2 := by nlinarith
  rw [residual_power hp,pow_one,mul_pow,div_pow]
  calc
    _ ≤ 2^2/s^2 * (s/4)^2 :=
      mul_le_mul (div_le_div_of_nonneg_right (by nlinarith : x^2 ≤ (2:ℝ)^2)
        (sq_nonneg _)) ha (sq_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem lift_point {s x r : ℝ} (hs : 5197/1000 ≤ s) (hl : -2 ≤ x) (hu : x ≤ 2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/(s-2)) (v : ℝ) :
    4*num s (refineAt s x r 1) x ≤ num s 0 x + 3*num s v x := by
  apply (mul_le_mul_iff_right₀ (show 0 < s-x by linarith)).mp
  have hL : 0 ≤ loss x := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (shrink hs hl hu hr hr') hL
  unfold remn at ht
  have h0 := factor s 0 x
  rw [zero_mul,sub_zero,one_pow,mul_one] at h0
  linarith only [h0,factor s (refineAt s x r 1) x,ht,
    mul_nonneg hL (sq_nonneg (1-v*(s-x))),factor s v x]

variable {I : Type} [Fintype I] {s r : ℝ}

theorem lifted (endpoint : ℝ) (x w : I → ℝ) (hs : 5197/1000 ≤ s)
    (hl : ∀ i,-2 ≤ x i) (hu : ∀ i,x i ≤ 2) (hw : ∀ i,0 ≤ w i)
    (hr : 0 ≤ r) (hr' : r ≤ 1/(s-2)) (v : ℝ) :
    4 * upperCost s endpoint x w r 1 ≤
      (spectral s endpoint x w).base + 3 * (spectral s endpoint x w).cost v := by
  have hz : (spectral s endpoint x w).base = (spectral s endpoint x w).cost 0 := by
    simp [Data.cost]
  rw [hz,formula,formula,upperCost]
  have hh : (∑ i,4 * (w i * num s (refineAt s (x i) r 1) (x i))) ≤
      ∑ i,(w i*num s 0 (x i) + 3*(w i*num s v (x i))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (lift_point hs (hl i) (hu i) hr hr' v) (hw i)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hh
  linarith only [hh]

theorem step_mono {x : ℝ} (hs : 2 < s) (hl : -2 ≤ x) (hu : x ≤ 2) (n : ℕ) :
    num s (refineAt s x r (n+1)) x ≤ num s (refineAt s x r n) x := by
  apply (mul_le_mul_iff_right₀ (show 0 < s-x by linarith)).mp
  have h : (x/s)^2 ≤ 1 := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < s))]
    nlinarith
  have he (j : ℕ) := factor s (refineAt s x r j) x
  have h₁ := he (n+1)
  have h₂ := he n
  change _ = loss x * (remn s x (refineAt s x r (n+1)))^2 at h₁
  change _ = loss x * (remn s x (refineAt s x r n))^2 at h₂
  rw [residual_power hs, pow_succ' (x/s) n,mul_assoc, mul_pow] at h₁
  rw [residual_power hs] at h₂
  have hL : 0 ≤ loss x := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h
    (mul_nonneg hL (sq_nonneg ((x/s)^n * remn s x r)))]

end Clone2.Quartic
