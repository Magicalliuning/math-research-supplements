import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Tail
def a (p : ℝ) := 10*p^2-1-5*p^4
def b (p : ℝ) := 5*p-10*p^3+p^5
noncomputable def L (A k : ℝ) := (k+698/1000)*(3-A)/(4*A)
noncomputable def d (A : ℝ) := A/3*(4*A/(3*(A+1)))^2
def g2 (A : ℝ) := (3-A)*(1+A)^3
noncomputable def cost (A k m : ℝ) :=
    3*L A k/(32*d A)+L A k^2/(24*m)
noncomputable def central (A k : ℝ) :=
    L A k^2/24*(1/(18/100)+1/(72/100))
theorem estimates :
    g2 (5/2)*(cost (5/2) (355/100) (1/5))^2 < (166/1000:ℝ)^2 ∧
    g2 (5/2)*(central (5/2) (355/100))^2 < (61/1000:ℝ)^2 ∧
    g2 (26/10)*(cost (26/10) (355/100) (1/5))^2 < (107/1000:ℝ)^2 ∧
    g2 (26/10)*(central (26/10) (355/100))^2 < (34/1000:ℝ)^2 ∧
    g2 (2735/1000)*(cost (2735/1000) (494/100) (1/5))^2 < (70/1000:ℝ)^2 ∧
    g2 (2735/1000)*(central (2735/1000) (494/100))^2 < (21/1000:ℝ)^2 ∧
    g2 (2885/1000)*(cost (2885/1000) (494/100) (1/10))^2 < (20/1000:ℝ)^2 := by
  norm_num [cost,central,L,d,g2]
noncomputable def margin (p A : ℝ) := A*(b p-(224/1000:ℝ)*a p)-
   (A-a p)*(2295/1000-264*A/1000)
theorem centerLeft (A : ℝ) :
    0 < margin (44/100) A := by
  have hs:=sq_nonneg (528/1000*A-(2295/1000+488/1000*a (44/100)-b (44/100)))
  unfold margin
  unfold a b at *
  linarith
theorem centerRight (A : ℝ) (h : A ≤ 3) :
    0 < margin (58/100) A := by
  unfold margin a b
  linarith [sq_nonneg (A-3)]
theorem ends :
    (26/10:ℝ) < a (687/1000) ∧ (2735/1000:ℝ)<a (705/1000) ∧
    (2885/1000:ℝ)<a (726542/1000000) ∧
    (let p:ℝ := 66/100
     5-30*p^2+5*p^4 < -(95/100)*(20*p-20*p^3)) ∧
    (2:ℝ)+1/(72/100-474/1000) < 1/(18/100:ℝ) + 1/(72/100:ℝ) ∧
    (2295/1000:ℝ)/3-444/1000+18/100 > 1/2 ∧
    (70/100:ℝ)-24/1000*(9/4)>3/5 := by norm_num [a]

theorem plus (c d z : ℝ) :
    3*c*(c*z+d)^2*(3*c*z-d)+3*c*(c*z+d)^3 = c^2*12*z*(c*z+d)^2 := by ring
theorem minus (u w t z : ℝ) :
    12*u*t*z+12*(t-u*w)*z^2-12*w*z^3 = 12*z*(u+z)*(t-w*z) := by ring
theorem divided (a u : ℝ) :
    g2 a-g2 u = (u-a)*((u+a)*(u^2+a^2-6)-8) := by unfold g2; ring

#print axioms estimates
#print axioms centerLeft
#print axioms centerRight
#print axioms ends
#print axioms plus
#print axioms minus
#print axioms divided
end Tail
