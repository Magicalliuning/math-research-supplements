import Mathlib
namespace OneSideBarrier

theorem costs (s : ℝ) (h₁ : 519704/100000 < s) (h₂ : s < 519705/100000) :
    2/(s-1) ≤ 47653/100000 ∧ (1+2/s)/2 ≤ 69242/100000 ∧
      (1+s/2)/2 ≤ 179927/100000 := by
  have h₃ : 0 < s-1 := by linarith
  have h₄ : 0 < s := by linarith
  refine ⟨?_, ?_, by linarith⟩
  · rw [div_le_iff₀ h₃]; linarith
  · have : 2/s ≤ (38484:ℝ)/100000 := by rw [div_le_iff₀ h₄]; linarith
    linarith

theorem obstruction (c C a b : ℝ) (hc : 15379/100000 ≤ c)
    (hC : C ≤ 47653/100000) (ha : a ≤ 69242/100000) (hb : b ≤ 179927/100000) :
    let u : ℝ := 57/100
    let m : ℝ := 46/100
    let t : ℝ := 985/1000
    let w : ℝ := 15/100
    let v := (1-t*m*u-w*m)/10
    t^2+w^2+v^2 < 1 ∧ t*m*u+w*m+10*v=1 ∧
    1/200 < c*((t+w*u+10*v)^2-((m*u)^2+m^2))
       - C*((1-m*u)^2+(u-m)^2+(1+m*u-u-m)^2/2) -
         (a+b*u^2-2*u) := by
  dsimp
  refine ⟨by norm_num, by norm_num, ?_⟩
  linarith

#print axioms costs
#print axioms obstruction
end OneSideBarrier
