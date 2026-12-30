import Mathlib
namespace SoloBound

theorem square (g m c : ℝ) (hc : c ≤ 1538/10000) :
    c*g^2+215/1000*(g-171/100*m)^2 ≤
      263/1000*m^2+371/1000*(g-m)^2 := by
  have h := mul_le_mul_of_nonneg_right hc (sq_nonneg g)
  nlinarith [sq_nonneg (220*g-335*m),sq_nonneg m]

theorem pick (u v x : ℝ) :
    128*(u-v)^2 ≤
      55*(x-171/100*v)^2 + 215*(x-171/100*u)^2 := by
  nlinarith [sq_nonneg (27000*x-171*(55*v+215*u)), sq_nonneg (u-v)]

theorem price (u v w f : ℝ) :
    (3394028*u^2-2*81802749*u*w+383832960*w^2)/1044743 ≤
      429*u^2+1799*v^2-2000*u*v+153*(w^2+f^2)+
      105*((u-w)^2+(v-f)^2)+238*(u+w-v-f)^2 := by
  have h₁ := sq_nonneg (496*f+133*v-238*u-238*w)
  have h₂ := sq_nonneg (1044743*v+(-1238*496+133*238)*u+(-238*496+133*238)*w)
  linarith only [h₁,h₂]

theorem joint (u t w : ℝ) :
    0 ≤ (3394028*(u^2+t^2)-2*81802749*(u+t)*w+2*383832960*w^2)/1044743 +
        128*(u-t)^2+120*(u-171/100*w)^2 := by
  let a : ℝ := 3394028+128*1044743
  let b : ℝ := -128*1044743
  let c : ℝ := -81802749
  let d : ℝ := a+120*1044743
  let e : ℝ := c-120*1044743*(171/100)
  let f : ℝ := 2*383832960+120*1044743*(171/100)^2
  have h₁ := sq_nonneg (a*t+b*u+c*w)
  have h₂ := sq_nonneg ((d*a-b^2)*u+(e*a-b*c)*w)
  have det : 0 < (d*a-b^2)*(f*a-c^2)-(e*a-b*c)^2 := by norm_num [a,b,c,d,e,f]
  have h₃ := mul_nonneg det.le (sq_nonneg w)
  dsimp [a,b,c,d,e,f] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

#print axioms square
#print axioms pick
#print axioms price
#print axioms joint
end SoloBound
