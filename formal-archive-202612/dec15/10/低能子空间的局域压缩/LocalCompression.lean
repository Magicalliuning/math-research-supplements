import Mathlib

/- Auxiliary estimates for the small-box compression argument.
   No assertion about the Wilson operator itself is formalized. -/
namespace LocalCompression

open Finset

theorem rounding_cost (g k m L s B : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hs : 0 < s)
    (hB : 0 ≤ B) (hsize : L ≤ 2*s*k)
    (hnear : m - k*s/L*g ≤ 8*s/L*B) :
    m/k - s/L*g ≤ 16*s^2/L^2*B := by
  rw [sub_le_iff_le_add, div_le_iff₀ hk]
  calc
    _ ≤ 8*s/L*B + k*s/L*g := sub_le_iff_le_add.mp hnear
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hsize (mul_nonneg hs.le hB)]

theorem transfer_root (b a m n : ℝ)
    (hm : 0 < m) (h : b*m ≤ a*m + n) : b ≤ a + n/m := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hm]
  nlinarith

theorem harmonic_entry {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (c d : ℝ) (hc : 0 ≤ c)
    (hx : ∑ i ∈ s, x i ^ 2 ≤ c) (hy : ∑ i ∈ s, y i ^ 2 ≤ d) :
    (∑ i ∈ s, x i * y i)^2 ≤ c*d := by
  exact (sum_mul_sq_le_sq_mul_sq s x y).trans
    (mul_le_mul hx hy (sum_nonneg fun i _ => sq_nonneg _) hc)

theorem first_order_cancellation {ι : Type*} (s : Finset ι) (w x e : ι → ℝ)
    (m : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hzero : ∑ i ∈ s, w i * x i = 0)
    (he : ∀ i ∈ s, |e i - x i| ≤ m) :
    |∑ i ∈ s, w i * e i| ≤ m := by
  have h : ∑ i ∈ s, w i * e i = ∑ i ∈ s, w i * (e i - x i) := by
    simp only [mul_sub, sum_sub_distrib, hzero, sub_zero]
  rw [h]
  calc
    _ ≤ ∑ i ∈ s, |w i * (e i - x i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i * m := by
      refine sum_le_sum ?_
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
    _ = m := by rw [← sum_mul, hs, one_mul]

theorem remove_padding (x L R c : ℝ) (hl : 0 < L) (hr : 0 < R)
    (hxy : L*x*R ≤ c) : x ≤ L⁻¹ * c * R⁻¹ := by
  field_simp
  nlinarith

end LocalCompression
#print axioms LocalCompression.rounding_cost
#print axioms LocalCompression.transfer_root
#print axioms LocalCompression.harmonic_entry
#print axioms LocalCompression.first_order_cancellation
#print axioms LocalCompression.remove_padding
