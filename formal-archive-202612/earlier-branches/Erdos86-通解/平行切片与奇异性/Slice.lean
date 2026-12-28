import Mathlib.Tactic

/-! Finite ingredients only. No assertion about conditional laws or compactness. -/
namespace E86Slice
noncomputable section
open Finset

theorem flip (a b c d w : ℝ) (hw : 0 ≤ w)
    (safe : a*b+c*d ≤ 1) : w*(a*b)+w*(c*d) ≤ w := by
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left safe hw

theorem collision {I : Type*} [Fintype I] (v : I → ℝ) :
    ∑ i, ∑ j, v i * v j = (∑ i, v i)^2 := by
  rw [sq, sum_mul_sum]

theorem block {I : Type*} [Fintype I] (m : I → ℝ) (x : I → ℝ)
    (c : ℝ) (hc : 0 < c) (hc' : ∑ i, m i = c) :
    (∑ i, m i*x i)^2/c = ∑ i, m i*((∑ j, m j*x j)/c)^2 := by
  rw [← sum_mul, hc']
  field_simp

theorem unweight {I : Type*} [Fintype I] (m f u r : I → ℝ)
    (binary : ∀ i, (r i)^2 = r i)
    (cal : ∀ i, (f i*u i)^2 = f i)
    (bound : 2*(∑ i, m i * (r i * (f i*u i))^2) ≤ ∑ i, m i * (f i*u i)^2) :
    2*(∑ i, m i * (r i * f i)) ≤ ∑ i, m i * f i := by
  simp only [mul_pow, binary, show ∀ i, f i^2 * u i^2 = f i from
    fun i => (mul_pow _ _ _).symm.trans (cal i)] at bound
  exact bound

theorem root_weight (x : ℝ) (hx : 0 < x) : (x * (Real.sqrt x)⁻¹)^2 = x := by
  rw [mul_pow, inv_pow, Real.sq_sqrt hx.le]
  field_simp

theorem cutoff (m M a e : ℝ) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (he : 0 ≤ e)
    (large : M ≤ m → m * a ≤ m * e) (small : a ≤ 1) : m*a ≤ m*e + M := by
  rcases le_total M m with h|h
  · exact le_add_of_le_of_nonneg (large h) hM
  · nlinarith only [h, mul_le_mul_of_nonneg_left small hm, mul_nonneg hm he]

theorem extremal (p s b c : ℝ) (hp : 1/2 < p) (hs : 0 ≤ s)
    (ac : 2*b ≤ s) (sing : c ≤ p*(1-s)) (total : b+c=p) : s=0 := by
  by_contra hn
  nlinarith only [ac, sing, total, mul_pos (sub_pos.mpr hp) (lt_of_le_of_ne hs (Ne.symm hn))]

theorem diagonal (a b c d : ℝ)
    (safe : a*c+b*d ≤ 1) (ha : a=0 ∨ a=1) (hc : c=0 ∨ c=1)
    (hb : b=0 ∨ b=1) (hd : d=0 ∨ d=1) :
    a+c ≤ 1+|a-b|+|c-d| := by
  rcases ha with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hb with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num at *

end
end E86Slice

#print axioms E86Slice.flip
#print axioms E86Slice.collision
#print axioms E86Slice.block
#print axioms E86Slice.unweight
#print axioms E86Slice.root_weight
#print axioms E86Slice.cutoff
#print axioms E86Slice.extremal
#print axioms E86Slice.diagonal
