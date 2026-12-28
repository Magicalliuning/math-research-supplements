import Mathlib
namespace OneAligned

theorem quartic (s : ℝ) (hs : s^3 - 2*s^2 - 17*s + 2 = 0) (hl : 5 < s) :
    3/8 ≤ 2/s ∧ 2/s ≤ 77/200 ∧ 8/(s-1)/s = (2-2/s-(2/s)^2)/4 := by
  have hx : 5197/1000 < s := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s^2+(3197/1000)*s-4/10 by nlinarith)]
  have hu : s < 16/3 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s^2+(10/3)*s+7/9 by nlinarith)]
  refine ⟨(le_div_iff₀ (by linarith : 0 < s)).2 (by linarith),
    (div_le_iff₀ (by linarith : 0 < s)).2 (by linarith), ?_⟩
  have h₀ : s ≠ 0 := by linarith
  have h₁ : s-1 ≠ 0 := by linarith
  field_simp
  nlinarith

theorem bernstein (A B C x : ℝ) :
    (1-x)^2*C + x*(1-x)*(4*(A/4+B/2+C)-C-(A+B+C)) + x^2*(A+B+C)
      = A*x^2+B*x+C := by ring

theorem contact (t : ℝ) :
    let u := (2-t-t^2)/4
    let k := u+t*(1-t)
    (1-u)+k=1+t*(1-t) ∧ (1-u)-k=t*(3*t-1)/2 ∧
      t*(1+t)/2+u=1-u := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

theorem price_obstruction (t : ℝ) (hl : 3/8 ≤ t) (hu : t ≤ 77/200) :
    let u := (2-t-t^2)/4
    (1+t*(1-t)+100*(t*(3*t-1)/2))*(101-121*u/2) <
      (t+100*t^2+11*u)^2 := by
  let u := (2-t-t^2)/4
  have hlo : 366/1000 ≤ u := by
    unfold u
    nlinarith
  have hhi : u ≤ 1/2 := by unfold u; nlinarith
  have hp : 1+t*(1-t)+100*(t*(3*t-1)/2) ≤ 17/4 := by nlinarith
  have hq : 101-121*u/2 ≤ 79 := by linarith
  have hr : 369/20 ≤ t+100*t^2+11*u := by nlinarith
  have h := mul_le_mul hp hq (show 0 ≤ 101-121*u/2 by linarith) (by norm_num)
  change _ * (101-121*u/2) < (t+100*t^2+11*u)^2
  nlinarith

#print axioms quartic
#print axioms bernstein
#print axioms contact
#print axioms price_obstruction
end OneAligned
