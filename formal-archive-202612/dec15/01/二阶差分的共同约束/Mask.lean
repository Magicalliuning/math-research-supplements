import Mathlib
namespace E86Mask
open Finset

theorem binary_pair (x y : ℝ) (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    (x-y)^2 = x+y-2*x*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

theorem alternatives (p z : ℝ) (h : z=1-2*p) (hz : z=0 ∨ z=1/2 ∨ z=1) :
    p=0 ∨ p=1/4 ∨ p=1/2 := by
  rcases hz with hz|hz|hz
  · right; right; linarith
  · right; left; linarith
  · left; linarith

theorem allowed_fee (p e k : ℝ)
    (hp : p ≤ e) (he : 12*e < 4-k/2)
    (hk : (k=0 ∧ p=1) ∨ (k=1 ∧ p=1/2) ∨
      (k=2 ∧ (p=0 ∨ p=1/4 ∨ p=1/2))) : p=0 := by
  rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,h⟩
  · linarith
  · linarith
  rcases h with rfl|rfl|rfl <;> norm_num at * <;> linarith

theorem erase_cost (q e : ℝ) (he : 0 ≤ e) :
    q - (if 12*e < q then q else 0) ≤ 12*e := by split <;> linarith

theorem total_cost {Ω : Type*} [Fintype Ω] (q e w : Ω → ℝ)
    (he : ∀ i, 0 ≤ e i) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i*q i) - (∑ i, w i*(if 12*e i < q i then q i else 0))
          ≤ 12*(∑ i, w i*e i) := by
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  linarith [mul_le_mul_of_nonneg_left (erase_cost (q i) (e i) (he i)) (hw i)]

theorem density_gap (p f a b c : ℝ) (h : f-a ≤ 12*b)
    (ha : a ≤ 1/2) (hp : p=f-b+c) : p ≤ 1/2+11*b+c := by linarith

theorem uniform_gap (p b c t : ℝ) (hc : 0 ≤ c)
    (hp : p ≤ 1/2+11*b+c) (ht : 1/2+t ≤ p) : t/11 ≤ b+c := by linarith

end E86Mask
#print axioms E86Mask.binary_pair
#print axioms E86Mask.alternatives
#print axioms E86Mask.allowed_fee
#print axioms E86Mask.erase_cost
#print axioms E86Mask.total_cost
#print axioms E86Mask.density_gap
#print axioms E86Mask.uniform_gap
