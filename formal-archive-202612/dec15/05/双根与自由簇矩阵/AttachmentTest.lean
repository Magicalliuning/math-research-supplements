import Mathlib
namespace AttachmentTest

def check (arm root target bound : ℚ) : Prop :=
  let den := 1/2 + arm+root+root
  let a := arm*root/den
  let c := root*root/den
  let t := arm*root*root/den
  a = target ∧ 2*(a-1/2)^2 ≥ (1/2)*(1+1/2) ∧
    (a+a+t)/(1+c) < bound ∧ bound ≤ (1+a)^2-1

theorem original : check (65/2) 16 8 64 := by norm_num [check]
theorem uniform : check (17/2) 4 2 8 := by norm_num [check]

#print axioms original
#print axioms uniform
end AttachmentTest
