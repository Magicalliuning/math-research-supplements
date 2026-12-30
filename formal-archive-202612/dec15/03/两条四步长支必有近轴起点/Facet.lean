import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Facet
def b (x : ℝ) := 5*x-10*x^3+x^5
def j (x : ℝ) := 5-10*x^2+x^4
noncomputable def q : ℝ := 13/100
noncomputable def opp (l h : ℝ) :=
    (1+q*h)^5 - (1809/1000) * b q * b h / j ((l-q)/(1+l*q))
theorem shortSide :
    let v : ℝ := 444/1000
    let D := 10*q^2-1-5*q^4+224/1000*b q
    0 < 4*v-D ∧ (4*v-D)^3 > 27*(1073/1000)^2*(1+q^2)^5*v ∧
    (8*v)^2 > (1073/1000)^2*(1+q^2)^5 := by norm_num [q,b]

theorem across :
    opp (375/1000) (55/100) < 13/10 ∧
    opp (55/100) (62/100) < 13/10 ∧
    opp (62/100) (65/100) < 13/10 ∧
    opp (65/100) (66/100) < 13/10 ∧
    b (375/1000) > b (55/100) ∧
    (809/1000:ℝ)^2 < 655/1000 := by norm_num [opp,b,j,q]

theorem meanTest (a z : ℝ) :
    324*((1-(a/3)^4)/4+(a-z)*(1-(a/3)^3)/3-a*z*(1-(a/3)^2)/2) =
    (3-a)*(5*a^3+15*a^2+45*a+27 - 2*z*(11*a^2+33*a+18)) := by ring

theorem choice (a : ℝ) (ha : 0 ≤ a) :
    2*(72/100)*(11*a^2+33*a+18) < 5*a^3+15*a^2+45*a+27 := by
  linarith [mul_nonneg (sq_nonneg (a-1/2)) (show 0 ≤ 125*a+104 by linarith)]

theorem monotone (a : ℝ) :
    (15*a^2+30*a+45)*(11*a^2+33*a+18) -
      (5*a^3+15*a^2+45*a+27)*(22*a+33) =
      55*a^4+330*a^3+270*a^2-54*a-81 := by ring

theorem radical (a : ℝ) :
    -(1+a)*(3-a)+2*(2-a) = a^2-4*a+1 := by ring

theorem squareSlope (a : ℝ) :
    -(1+a)^3+3*(3-a)*(1+a)^2 = 4*(2-a)*(1+a)^2 := by ring

theorem strictBend (a : ℝ) (lo : 3/10 ≤ a) (hi : a ≤ 3) :
    a^2-4*a+1 < 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

def T (a z : ℝ) := 2*(2-a)*(a+z)-(1+a)*(3-a)
theorem marginal (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (h : 2*z*(11*a^2+33*a+18) ≤ 5*a^3+15*a^2+45*a+27) :
    T a z < 0 := by
  unfold T
  by_cases h2 : 2 ≤ a
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) hz, sq_nonneg (a-1)]
  have hD : 0 < 11*a^2+33*a+18 := by nlinarith [sq_nonneg a]
  have h4 : 0 < a^3*(a+1) := mul_pos (pow_pos ha 3) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 2-a by linarith)
  by_contra! hh
  linarith [mul_nonneg hD.le hh]

theorem regression :
    2*(2-(1:ℝ)) = 2 ∧ 2*(1-(1:ℝ)) = 0 ∧ T (1/2) (9/10) = 45/100 ∧
    (5*(1/2:ℝ)^3+15*(1/2:ℝ)^2+45*(1/2:ℝ)+27) <
      2*(9/10)*(11*(1/2:ℝ)^2+33*(1/2:ℝ)+18) := by norm_num [T]

theorem rCost (r m B V M : ℝ) (h : r^2=1-m) (hv : M ≤ V) :
    (1-m)*(B-V)-m*(V-M)/2 ≤ r*(r*B-V+(1-r)*M) := by
  rw [show m=1-r^2 by linarith]
  linarith [mul_nonneg (sq_nonneg (1-r)) (sub_nonneg.mpr hv)]

theorem critical (A a z g G b h r w c : ℝ) :
    ((A+z)*g-(a+z)*G)*(r*b+a*h)-(A-a)*(w-z*h)*g+(A-a)*(a+z)*G*c =
    r*b*((a+z)*(g-G)+(A-a)*g) - (A-a)*w*g +
      (a+z)*(A*g-a*G)*h + (A-a)*(a+z)*G*c := by ring

#print axioms shortSide
#print axioms across
#print axioms meanTest
#print axioms choice
#print axioms monotone
#print axioms radical
#print axioms squareSlope
#print axioms strictBend
#print axioms marginal
#print axioms regression
#print axioms rCost
#print axioms critical
end Facet
