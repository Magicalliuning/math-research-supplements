import Mathlib

/-! Local algebra for the valuation and quotient arguments only. -/
namespace A402459.NormWeights
open Finset

theorem dimensionCost (a b t r : ℝ) :
    (a-b)*(t*(t+1)-(t-r)*(t-r+1))/2 =
      (t-r+1)*r*(a-b) + (a-b)*r*(r-1)/2 := by ring

theorem pivotWidth (a b r M N u v : ℝ)
    (hu : u+r*a ≤ M) (hv : -v-r*b ≤ N)
    (h : M+N ≤ r*(a-b)) : u ≤ v := by linarith

theorem bounds (a b r j u w M N : ℝ)
    (ht : w+r*a ≤ M) (ht' : -w-r*b ≤ N)
    (hu : u+j*a ≤ M) (hv : -u-j*b ≤ N)
    (h : M+N ≤ r*(a-b)) :
    (r-j)*b ≤ u-w ∧ u-w ≤ (r-j)*a := by
  constructor <;> linarith

theorem localOrders {ι : Type*} [Fintype ι] (a : ℕ) (v : ι → ℕ)
    (h : ∑ i, v i = a) :
    ∑ i, (a - (a - v i)) = a := by
  calc
    _ = ∑ i, v i := by
      apply sum_congr rfl
      intro i hi
      have hv : v i ≤ a := h ▸ single_le_sum (f := v) (fun _ _ => Nat.zero_le _) hi
      omega
    _ = _ := h

theorem normLoss (f p t z delta loss : ℕ)
    (h : t * f ≤ z + t * delta + loss) :
    t * min p f ≤ z + t * min p delta + loss := by
  rcases le_total delta p with hdp | hpd
  · rw [min_eq_right hdp]
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans h
  · rw [min_eq_left hpd]
    have h₁ := Nat.mul_le_mul_left t (min_le_left p f)
    omega

theorem matchNorm (x y Q : ℚ) (h : 2*(y^2-x^2)=Q) :
    (y-x)^2 + (y+x)^2 = 4*x^2+Q ∧
    (y-x)^2 * (y+x)^2 = Q^2/4 := by
  rw [← h]
  constructor <;> ring

theorem branches (T Z Q : ℚ) (h : (T-Z)*(T+Z)=Q) :
    (T-Z)^2 - 2*T*(T-Z)+Q = 0 := by
  rw [← h]
  ring

theorem saturates {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (h : ∀ i, u i ≤ v i) (hs : ∑ i, u i = ∑ i, v i) :
    ∀ i, u i = v i := by
  classical
  have hz : ∑ i, (v i - u i) = 0 := by rw [sum_sub_distrib, hs, sub_self]
  intro i
  have hj := (sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (h j))).mp hz i (mem_univ i)
  exact (sub_eq_zero.mp hj).symm

#print axioms dimensionCost
#print axioms pivotWidth
#print axioms bounds
#print axioms localOrders
#print axioms normLoss
#print axioms matchNorm
#print axioms branches
#print axioms saturates

end A402459.NormWeights
