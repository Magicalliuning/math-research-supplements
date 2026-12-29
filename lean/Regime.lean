import Moments
open scoped Real
namespace Wave.Mom
noncomputable section
variable {n : ℕ}

structure Par (n : ℕ) where
  m : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

def base (p : Par n) : ℝ := n*p.m^2 + 4*p.y^2

structure Good (p : Par n) : Prop where
  card : 0 < (n:ℝ)
  mp : 0 ≤ p.m
  yn : p.y ≤ 0
  ap : 0 ≤ p.a
  bp : 0 ≤ p.b
  cp : 0 ≤ p.c
  tot : n*p.m+4*p.y=1
  third : p.b-1/n ≤ p.a^2
  fourth : moment n p.b
  coef : 1 ≤ p.b*n
  range : 1/2 < base p ∧ base p ≤ 1
  test1 : 1-base p ≤ 3*n*p.m^2
  test2 : (6-2*n*p.b)*(1-base p) ≤ 4*n*p.m^2
  tail : 1/4-p.y+3*p.y^2 ≤ 6*p.m^2
  linear : 2*p.y^2 ≤ 6*p.m^2
  level : 1 ≤ n*p.m
  cap : 3 ≤ 4*p.c*(2*(n*p.m)-1)^2

def R4 : Par 5 := ⟨178077/500000,-78077/400000,1,1,1⟩
def R5 : Par 4 := ⟨317/800,-117/800,577351/1000000,7/12,4/25⟩

theorem good4 : Good R4 := by
  constructor <;> norm_num [base,R4]
  exact moment5
theorem good5 : Good R5 := by
  constructor <;> norm_num [base,R5]
  exact moment4

theorem tail_one {m y t : ℝ} (hy : y ≤ 0) (ht : t ∈ Set.Icc (-1/2:ℝ) (1/2))
    (h : 1/4-y+3*y^2 ≤ 6*m^2) :
    t^4 ≤ y^4+4*y^3*(t-y)+6*m^2*(t-y)^2 := by
  have hh : t^2+2*y*t+3*y^2 ≤ 6*m^2 := by
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg hy (sub_nonneg.mpr ht.1),
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (t-y))]

theorem tail_all {m y : ℝ} (hy : y ≤ 0) (z : Fin 4 → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (-1/2:ℝ) (1/2))
    (h : 1/4-y+3*y^2 ≤ 6*m^2) :
    p4 z ≤ 4*y^4+4*y^3*((∑ i,z i)-4*y)+6*m^2*p2 (fun i => z i - y) := by
  have hg := Finset.sum_le_sum (s:=Finset.univ) fun i _ => tail_one hy (hz i) h
  simpa only [p2,p4,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
     Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using hg

end
end Wave.Mom

#print axioms Wave.Mom.good4
#print axioms Wave.Mom.good5
