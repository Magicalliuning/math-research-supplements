import LedgerStep

/-! A single logarithmic tangent bounds the sparse-state total influence by 37. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

lemma ln_four : log 4 ≤ (7:ℝ)/5 := by
  have h := log_le_log (show (0:ℝ) < 4 by norm_num)
    (show (4:ℝ) ≤ (61/60)^84 by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 61/60)]

lemma ln_slab {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    -log c * (c*(1-c)) ≤ 169/640 := by
  have h := log_le_sub_one_of_pos (show 0 < (4*c)⁻¹ by positivity)
  rw [log_inv,log_mul (by norm_num) hc.ne'] at h
  have hx : -log c * c ≤ 1/4 + 2*c/5 := by
    have ha := mul_le_mul_of_nonneg_right h hc.le
    rw [sub_mul,inv_eq_one_div,show 1/(4*c)*c=1/4 by field_simp] at ha
    linarith only [ha,mul_le_mul_of_nonneg_right ln_four hc.le]
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hc'))
  linarith only [sq_nonneg (16*c-3)]

lemma influence_bound {c I k L : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hh : I^2 ≤ L*(c*(1-c))) (hl : L ≤ 5*k) (hk : k ≤ 11-1024*log c) : I ≤ 37 := by
  have hx := hh.trans (mul_le_mul_of_nonneg_right hl (mul_nonneg hc.le (sub_nonneg.mpr hc')))
  have hm := hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (by norm_num)) (mul_nonneg hc.le (sub_nonneg.mpr hc')))
  by_contra! hi
  linarith only [hm,sq_nonneg (2*c-1),ln_slab hc hc',sq_nonneg (I-37),hi]

#print axioms influence_bound

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
