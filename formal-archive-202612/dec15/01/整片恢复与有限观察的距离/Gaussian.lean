import Mathlib

namespace E86Gauss

theorem switch_face (a b c d u v w z : ℝ)
    (hu : u^2=1) (hv : v^2=1) (hw : w^2=1) (hz : z^2=1)
    (h : a*b*c*d = -1) :
    (a*u*v)*(b*v*w)*(c*w*z)*(d*z*u) = -1 := by
  calc
    _ = (a*b*c*d)*u^2*v^2*w^2*z^2 := by ring
    _ = -1 := by rw [hu,hv,hw,hz,h]; norm_num

theorem target_flip (a b c : ℝ) :
    (-a)*(-b)=a*b ∧ c*(-a)=-(c*a) := by constructor <;> ring

theorem pair_risk (f g : ℝ) (e : Bool) :
    min f g ≤ (if e then f else 0) + (if !e then g else 0) := by
  cases e <;> simp

theorem path_product (a b c d e f : ℝ) (hb : b^2=1) (he : e^2=1) :
    ((a*b)*(b*c))*((d*e)*(e*f)) = (a*d)*(c*f) := by
  calc
    _ = (a*d)*(c*f)*b^2*e^2 := by ring
    _ = _ := by rw [hb,he]; ring

theorem single_query (a b c d : ℝ) (hb : b^2=1) (h : b=d) :
    (a*b)*(c*d)=a*c := by
  rw [← h]
  calc
    _ = (a*c)*b^2 := by ring
    _ = _ := by rw [hb]; ring

theorem whitening_cost (r s t p : ℝ) (hs : 0 < s) (hp : 0 < p)
    (h : (1:ℝ)/2-r*t/(s*p) ≤ 1/4) :
    (s*p)^2 ≤ 16*r^2*t^2 := by
  have h1 : (1:ℝ)/4 ≤ r*t/(s*p) := by linarith
  have h2 := (le_div_iff₀ (mul_pos hs hp)).mp h1
  have h3 : 0 ≤ 4*r*t-s*p := by linarith
  have h4 : 0 ≤ 4*r*t+s*p := by linarith [mul_pos hs hp]
  nlinarith only [mul_nonneg h3 h4]

theorem fixed_cost (r s t p m : ℝ)
    (h : (s*p)^2 ≤ 16*r^2*t^2) (hp : p^2=2*Real.pi)
    (ht : t^2 ≤ 2*m+1) : Real.pi*s^2 ≤ 8*r^2*(2*m+1) := by
  rw [mul_pow,hp] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left ht (sq_nonneg r)]

theorem choice_cost (r s t p L : ℝ)
    (h : (s*p)^2 ≤ 16*r^2*t^2) (hp : p^2=2*Real.pi)
    (ht : t^2 ≤ 4*L) : Real.pi*s^2 ≤ 32*r^2*L := by
  rw [mul_pow,hp] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left ht (sq_nonneg r)]

theorem majority_bound (r u P : ℝ) (hr : 0 < r)
    (h1 : 2*P^2*u ≤ r^2) (h2 : 4*P^2*r^2 ≤ 1) :
    P^2/(4*r^2)*(u+2*r^4) ≤ 1/4 := by
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4*r^2)).mpr
  nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]

theorem error_union (a b : ℝ) (h : a ≤ 1/8) (k : b ≤ 1/9) :
    a+b < 1/4 := by linarith

theorem gain_order (n : ℕ) (hn : 1 ≤ n) :
    ((n:ℝ)-1+2)/(2*n) = 1/2+1/(2*n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

theorem count_moves (a b c d : ℕ)
    (hc : c ≤ 2) (hd : d ≤ 2) (he : c ≠ 2 ∨ d ≠ 2) (h : a<c) (k : b<d) :
    (a=0 ∧ b=0 ∧ ((c=1 ∧ d=1) ∨ (c=1 ∧ d=2) ∨ (c=2 ∧ d=1))) ∨
    (a=0 ∧ b=1 ∧ c=1 ∧ d=2) ∨ (a=1 ∧ b=0 ∧ c=2 ∧ d=1) := by omega

end E86Gauss

#print axioms E86Gauss.switch_face
#print axioms E86Gauss.target_flip
#print axioms E86Gauss.pair_risk
#print axioms E86Gauss.path_product
#print axioms E86Gauss.single_query
#print axioms E86Gauss.whitening_cost
#print axioms E86Gauss.fixed_cost
#print axioms E86Gauss.choice_cost
#print axioms E86Gauss.majority_bound
#print axioms E86Gauss.error_union
#print axioms E86Gauss.gain_order
#print axioms E86Gauss.count_moves
