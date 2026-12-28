import Mathlib
namespace TwoBlocks
theorem kernel (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a*b/(a^2+b^2) ∧ a*b/(a^2+b^2) ≤ 1/2 := by
  constructor
  · positivity
  · by_cases h : a^2+b^2=0
    · rw [h]; norm_num
    · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))]
      nlinarith [sq_nonneg (a-b)]

theorem split (a b u p q : ℝ) (h : a^2+b^2 ≠ 0) :
    a*u*(a*b/(a^2+b^2)*q)+u*b*(a*b/(a^2+b^2)*p) +
    u*((a^2/(a^2+b^2))*(u-q*b)+(b^2/(a^2+b^2))*(u-a*p)) = u^2 := by
  field_simp
  ring

theorem det (x w y f t : ℝ) (hx : 173/100 ≤ x)
    (hw : w ≤ 30/100) (hy : 54/100 ≤ y) (hf : f ≤ 49/100)
    (ht : 384/1000 ≤ t) :
    14/100 ≤ (1-w)*y*t + (x-1)*(y-f) := by
  have h₁ : 70/100* (54/100:ℝ) ≤ (1-w)*y :=
    mul_le_mul (by linarith) hy (by norm_num) (by linarith)
  have h₂ := mul_le_mul h₁ ht (by norm_num) (by linarith)
  have h₃ : (73/100:ℝ)*(5/100) ≤ (x-1)*(y-f) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

theorem elim (x w y f t m n : ℝ) :
    y*t*((1-w)*m-(x-1)*n)+(x-1)*((y-f)*m+y*t*n) =
     ((1-w)*y*t+(x-1)*(y-f))*m := by ring

theorem finish (N e : ℝ) (he : 0 ≤ e)
    (h : N^2 ≤ 2*85*e*N + 2*(2*40*e*(N+85*e)+4*250*e*(N+e))) :
    N ≤ 2400*e := by
  by_contra! hf
  nlinarith [sq_nonneg (N-2400*e),
             mul_nonneg he (sub_nonneg.mpr hf.le), sq_nonneg e]

theorem bracket :
   let u : ℝ := 57/100
   let f : ℝ := 46/100
   let w := u*f
   (1745/1000-1)^2 < (1-w)^2+(u-f)^2 ∧
   (1-w)^2+(u-f)^2 < (1747/1000-1)^2 := by norm_num

theorem scalar (c C a b x : ℝ) (hc : 15379/100000 ≤ c)
    (hC : C ≤ 47653/100000) (ha : a ≤ 69242/100000) (hb : b ≤ 179927/100000)
    (hx : 1745/1000 ≤ x) :
    let u : ℝ := 57/100
    let f : ℝ := 46/100
    let w := u*f
    1/125 < c*(x^2-w^2-f^2) -
     C*((1-w)^2+(u-f)^2+(1+w-u-f)^2/2) - (a+b*u^2-2*u) := by
  dsimp
  have xp : (1745/1000:ℝ)^2 ≤ x^2 := by nlinarith
  have p := mul_le_mul hc xp (by norm_num) (by linarith)
  have q := mul_le_mul_of_nonneg_left xp (by linarith : 0 ≤ c)
  linarith

#print axioms kernel
#print axioms split
#print axioms det
#print axioms elim
#print axioms finish
#print axioms bracket
#print axioms scalar
end TwoBlocks
