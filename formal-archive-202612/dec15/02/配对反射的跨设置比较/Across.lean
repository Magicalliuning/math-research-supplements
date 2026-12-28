import Mathlib
namespace Across
theorem scalar (u v w j : ℝ) :
    0 ≤ 429*u^2+1799*v^2-2000*u*v+153*(w^2+j^2)+170*j^2+
        105*((u-w)^2+(v-j)^2)+238*(u+w-v-j)^2 := by
  let a : ℝ := 666
  let b : ℝ := 496*a-238^2
  let e : ℝ := 133*a-238^2
  let f : ℝ := -238*a+133*238
  let c : ℝ := (2142*a-133^2)*b-f^2
  let k : ℝ := (-1238*a+133*238)*b-e*f
  let n : ℝ := (772*a-238^2)*b-e^2
  have h₀ := sq_nonneg (a*j-238*w+133*v-238*u)
  have h₁ := sq_nonneg (b*w+e*u+f*v)
  have h₂ := sq_nonneg (c*v+k*u)
  dsimp [a,b,c,e,f,k] at h₀ h₁ h₂
  have hn : 0 < n*c-k^2 := by norm_num [n,c,k,b,e,f,a]
  have h₃ := mul_nonneg hn.le (sq_nonneg u)
  dsimp [n,c,k,b,e,f,a] at h₃
  linarith only [h₀,h₁,h₂,h₃]
theorem mean (a b c : ℝ)
    (hc : c ≤ 153793/1000000) :
    c*(a+b)^2 ≤ 263/1000*a^2+371/1000*b^2 := by
  have h := mul_le_mul_of_nonneg_right hc (sq_nonneg (a+b))
  nlinarith [sq_nonneg (109207*a-153793*b)]
theorem deduction (j z : ℝ) (hz : 0 ≤ z) (hj : 3*j ≤ 4*z) :
    170/1000*j-228/1000*z ≤ -(1/1000)*z := by linarith
#print axioms scalar
#print axioms mean
#print axioms deduction
end Across
