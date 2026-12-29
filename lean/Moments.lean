import Threshold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open scoped Real
namespace Wave.Mom
noncomputable section
variable {n : ℕ}

def p2 (x : Fin n → ℝ) := ∑ i, x i ^ 2
def p3 (x : Fin n → ℝ) := ∑ i, x i ^ 3
def p4 (x : Fin n → ℝ) := ∑ i, x i ^ 4
def moment (n : ℕ) (b : ℝ) := ∀ z : Fin n → ℝ, (∑ i, z i) = 0 → p4 z ≤ b*(p2 z)^2

theorem p2_nn (x : Fin n → ℝ) : 0 ≤ p2 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem fourth_easy (x : Fin n → ℝ) : p4 x ≤ p2 x ^ 2 := by
  rw [p4,p2,sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [show x i ^ 4 = x i ^ 2 * x i ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun i => x i ^ 2) (fun _ _ => sq_nonneg _) hi) (sq_nonneg _)

theorem walsh (a b c d : ℝ) (hs : a+b+c+d=0) :
    a^4+b^4+c^4+d^4 ≤ 7/12*(a^2+b^2+c^2+d^2)^2 := by
  rw [show d = -(a+b+c) by linarith]
  linarith only [add_nonneg (add_nonneg
    (sq_nonneg ((a+b)^2-(a+c)^2)) (sq_nonneg ((a+c)^2-(b+c)^2)))
    (sq_nonneg ((b+c)^2-(a+b)^2))]
theorem moment4 : moment 4 (7/12) := by
  intro z hz
  simp [p2,p4,Fin.sum_univ_succ] at hz ⊢
  simpa only [add_assoc] using walsh (z 0) (z 1) (z 2) (z 3) (by simpa only [add_assoc] using hz)
theorem moment5 : moment 5 1 := by
  intro z _
  rw [one_mul]
  exact fourth_easy _

theorem cubic_cs (z : Fin n → ℝ) (hz : (∑ i,z i)=0) (r : ℝ) :
    p3 z ^ 2 ≤ p2 z * (p4 z - 2*r*p2 z + n*r^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun i => z i ^ 2 - r)
  have e : (∑ i,z i * (z i ^ 2 - r)) = p3 z := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hz,zero_mul,sub_zero,p3]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have g : (∑ i,(z i ^ 2 - r)^2) = p4 z - 2*r*p2 z + n*r^2 := by
    simp only [show ∀ x : ℝ, (x^2-r)^2 = x^4-2*r*x^2+r^2 from fun x => by ring,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,p2,p4]
  rw [e,g] at h
  exact h

theorem cubic_upper {a b : ℝ} (ha : 0 ≤ a) (hn : 0 < (n:ℝ))
    (hab : b-1/n ≤ a^2) (hm : moment n b) (z : Fin n → ℝ) (hz : (∑ i,z i)=0) :
    p3 z ≤ a * p2 z * √(p2 z) := by
  have hv := p2_nn z
  have h := cubic_cs z hz (p2 z / n)
  have e : p4 z - 2*(p2 z/n)*p2 z + n*(p2 z/n)^2 ≤ a^2 * p2 z ^ 2 := by
    rw [show p4 z - 2*(p2 z/n)*p2 z + n*(p2 z/n)^2 = p4 z - (1/n)*p2 z ^ 2 by
      field_simp; ring]
    linarith only [hm z hz,mul_le_mul_of_nonneg_right hab (sq_nonneg (p2 z))]
  have hb : p3 z ^ 2 ≤ (a*p2 z*√(p2 z))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hv]
    linarith only [h,mul_le_mul_of_nonneg_left e hv]
  exact le_of_sq_le_sq hb (by positivity)

end
end Wave.Mom

#print axioms Wave.Mom.cubic_upper
#print axioms Wave.Mom.moment4
