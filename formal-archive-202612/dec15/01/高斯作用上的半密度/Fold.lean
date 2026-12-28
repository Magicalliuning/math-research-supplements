import Mathlib
namespace E86Fold

theorem walsh_energy (x y z w t : ℝ) :
    4 * (x^2+y^2+z^2+w^2 + 2*t*(x*y+x*z+y*w+z*w) + 2*t^2*(x*w+y*z)) =
       (1+t)^2*(x+y+z+w)^2 + (1-t^2)*((x+y-z-w)^2+(x-y+z-w)^2)
       + (1-t)^2*(x-y-z+w)^2 := by ring

theorem floor_plus (t d : ℝ) (hd : 0 ≤ d) (h : |t| ≤ 1-d) :
    d^2 ≤ (1+t)^2 := by
  have hh := (abs_le.mp h).1
  exact pow_le_pow_left₀ hd (by linarith) 2

theorem floor_minus (t d : ℝ) (hd : 0 ≤ d) (h : |t| ≤ 1-d) :
    d^2 ≤ (1-t)^2 := by
  have hh := (abs_le.mp h).2
  exact pow_le_pow_left₀ hd (by linarith) 2

theorem floor_middle (t d : ℝ) (hd : 0 ≤ d) (h : |t| ≤ 1-d) :
    d^2 ≤ 1-t^2 := by
  have a := (abs_le.mp h).1
  have b := (abs_le.mp h).2
  have hh := mul_le_mul (show d ≤ 1-t by linarith) (show d ≤ 1+t by linarith)
      hd (show 0 ≤ 1-t by linarith)
  linarith

theorem slab_rank (n w r : ℝ) (hw : 0 < w) (hr : r ≤ 3*n/w) :
    2*r*w^2 ≤ 6*n*w := by
  have x := (le_div_iff₀ hw).mp hr
  nlinarith only [mul_le_mul_of_nonneg_right x hw.le]

theorem square_blocks (a b : ℝ) (hb : 0 ≤ b) (h : b ≤ 2*a) :
    8*a^2+4*b^2 ≤ 24*a^2 := by
  nlinarith only [pow_le_pow_left₀ hb h 2]

theorem whiten_cost (n w e : ℝ) (he : e^2 ≤ 24*(6*n*w)) :
    (n^2*e)^2 ≤ 144*n^5*w := by
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (n^2))]

theorem rate_pow (n : ℝ) (hn : 0 < n) :
    144*n^5*(1/n^10)=144/n^5 := by field_simp

theorem positive_perturb (x : ℝ) (h : |x| ≤ 1/2) :
    0 < 1+x ∧ 0 < 1-x^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at hh
  constructor <;> linarith [(abs_le.mp h).1]

theorem ratio_exponent (x : ℝ) (h : 0 < 1+x) :
    1-2*(x/(1+x)) = (1-x)/(1+x) := by
  field_simp
  ring

theorem ratio_square (x : ℝ) :
    (1+x)^2*((1-x)/(1+x)) = 1-x^2 := by
  field_simp
  ring

theorem mixed_cov (a b c d r : ℝ) (h : a=b) (k : c=d) :
    (1-r)*a+r*c=(1-r)*b+r*d := by rw [h,k]

theorem fold_limit (a b c d e f g h : ℝ)
    (hp : a+c ≤ 1 ∨ b+d ≤ 1) :
    min (e+g) (f+h) ≤ 1 + |a-e|+|b-f|+|c-g|+|d-h| := by
  rcases hp with hp|hp
  · apply le_trans (min_le_left _ _)
    linarith [neg_le_abs (a-e),neg_le_abs (c-g),abs_nonneg (b-f),abs_nonneg (d-h)]
  · apply le_trans (min_le_right _ _)
    linarith [neg_le_abs (b-f),neg_le_abs (d-h),abs_nonneg (a-e),abs_nonneg (c-g)]

theorem same_middle (a b c d : ℝ) (h : a=b) (k : c=d)
    (hp : a+c ≤ 1 ∨ b+d ≤ 1) : a+b+c+d ≤ 2 := by
  rcases hp with hp|hp <;> linarith

theorem both_phases (a b c d e f g h : ℝ)
    (p : a+b+g+h ≤ 2) (q : e+f+c+d ≤ 2) :
    (a+e)/2+(b+f)/2+(c+g)/2+(d+h)/2 ≤ 2 := by linarith

theorem four_pairs (a b : ℝ) (h : a ≤ 2) (g : b ≤ 2) : (a+b)/8 ≤ 1/2 := by
  linarith

theorem keep_score (a b e : ℝ) (h : a-b ≤ 11*e) (k : 11*e < a-1/2) :
    1/2 < b := by linarith

theorem alternating_obstruction (x y z : ℤ)
    (hz : z=1 ∨ z= -1) (h : (x+y)%4 = (x+z)%4) :
    (x+y+z)%4 ≠ x%4 := by omega

end E86Fold

#print axioms E86Fold.walsh_energy
#print axioms E86Fold.floor_plus
#print axioms E86Fold.floor_minus
#print axioms E86Fold.floor_middle
#print axioms E86Fold.slab_rank
#print axioms E86Fold.square_blocks
#print axioms E86Fold.whiten_cost
#print axioms E86Fold.rate_pow
#print axioms E86Fold.positive_perturb
#print axioms E86Fold.ratio_exponent
#print axioms E86Fold.ratio_square
#print axioms E86Fold.mixed_cov
#print axioms E86Fold.fold_limit
#print axioms E86Fold.same_middle
#print axioms E86Fold.both_phases
#print axioms E86Fold.four_pairs
#print axioms E86Fold.keep_score
#print axioms E86Fold.alternating_obstruction
