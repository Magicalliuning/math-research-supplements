import RowSelection
import EndCurve

/-! Transfer the scalar 162 comparison to the full two-coordinate
admissibility region when the least eigenvalue is at most −12/25.
The operator-to-data construction is a separate question. -/
noncomputable section
open scoped Real
namespace Qutrit.RowWindow
open Qutrit.CommonList

theorem high_bound {ι : Type*} [Fintype ι] {m H : ℝ} (D : Data ι m H)
    (h0 : 12/25 ≤ m) : 7*H + 17*m ≤ 16 := by
  have hh : (3/4:ℝ)/(1+(3/4)^2) ≤ m := by norm_num; linarith
  have h := price D (le_refl (3/4)) (by norm_num) hh
  unfold A B at h
  linarith

theorem critical_region {ι : Type*} [Fintype ι] {m H : ℝ} (D : Data ι m H)
    (h0 : 12/25 ≤ m) (hm : m ≤ 1/2) : Region17 m H := by
  have h := high_bound D h0
  refine ⟨hm,?_,?_⟩
  · have hs : 7/5 ≤ √2 := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    unfold peak
    linarith only [h,h0,hs]
  · intro _ hd
    by_contra! hbad
    have he := below_three_quarters D (by linarith) hm hd hbad
    have hp : 0 < H-m := by linarith
    linarith only [(div_lt_iff₀ hp).mp he,h,h0]

theorem whole_arc {ι : Type*} [Fintype ι] {m H : ℝ} (D : Data ι m H)
    (h0 : 12/25 ≤ m) (hm : m ≤ 1/2) {k : ℝ}
    (hk : splitPoint ≤ k) (hk' : k ≤ 1) : A k * H + B k * m ≤ 1 := by
  have h := curve_price (fits_of_region17 (critical_region D h0 hm)) hk hk'
  unfold A B
  linarith only [h]

theorem residual {ι : Type*} [Fintype ι] {m H : ℝ} (D : Data ι m H)
    (hm : m ≤ 1/2) (hH : H ≤ peak) (h : ¬ Region17 m H) :
    √2/4 < m ∧ m < 12/25 ∧ 1/2 < H-m ∧ (H-m)*(1-(H-m)) < m^2 ∧
    splitPoint < m/(H-m) ∧ m/(H-m) < 3/4 := by
  have hl : m < 12/25 := lt_of_not_ge fun h0 => h (critical_region D h0 hm)
  unfold Region17 at h
  push Not at h
  obtain ⟨hb,hd,hbad⟩ := h hm hH
  refine ⟨hb,hl,hd,hbad,?_,below_three_quarters D (by have := Real.sqrt_nonneg 2;linarith)
    hm hd hbad⟩
  apply (lt_div_iff₀ (by linarith : 0 < H-m)).mpr
  have he : (1+splitPoint)*(√2/4) = 1/2 := by
    unfold splitPoint
    linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have ht := mul_lt_mul_of_pos_left hb (show 0 < 1+splitPoint by linarith [peak_id.1])
  linarith only [he,ht,mul_le_mul_of_nonneg_left hH peak_id.1,peak_id.2.2.2.1]

#print axioms high_bound
#print axioms critical_region
#print axioms whole_arc
#print axioms residual
end Qutrit.RowWindow
