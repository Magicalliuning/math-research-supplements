import LedgerStep

/-! Collect the rational estimates in four ranges of component counts. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

lemma close {k I V b u v : ℝ} (hk : 0 < k) (hb : 0 ≤ b)
    (hi : 0 ≤ I) (hh : I ≤ 5*k*b) (hr : I ≤ (k+4)*b + 1/32)
    (hu : V ≤ u*b) (hv : (k+4)*I ≤ v*k) (ht : u+2*v/5+1/16 ≤ 24) :
    V + debt k I ≤ 24*b := by
  rw [debt,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right hr hi,mul_le_mul_of_nonneg_right hv hb,
    mul_le_mul_of_nonneg_right hu hk.le,mul_le_mul_of_nonneg_right ht (mul_nonneg hk.le hb)]

lemma tiny_cost {k I : ℝ} (hk : 2 ≤ k) (hk' : k ≤ 70) (hi : I^2 ≤ 5*k/4) :
    (k+4)*I ≤ 101/8*k := by
  have hv : I ≤ 75/8 := by linarith only [hi,hk',sq_nonneg (I-75/8)]
  have hp : I ≤ 13/16*k := by
    have hh : I^2 ≤ (13/16*k)^2 := by
      linarith only [hi,hk,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ k)]
    exact le_of_sq_le_sq hh (by linarith)
  linarith only [hp,mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ k)]

lemma middle_cost {k I : ℝ} (hk : 71 ≤ k) (hk' : k ≤ 144) (hi : I^2 ≤ 5*k/4) :
    (k+4)*I ≤ 15*k := by
  have hv : I ≤ 14 := by linarith only [hi,hk',sq_nonneg (I-14)]
  linarith only [hk,hv,mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ k)]

lemma big_cost {k I : ℝ} (hk : 144 ≤ k) (hi : I^2 ≤ 5*k/4) (hh : I ≤ 37) :
    (k+4)*I ≤ 149/4*k := by
  by_cases ht : 800 ≤ k
  · linarith only [ht,hh,mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ k)]
  have hv : I ≤ 32 := by linarith only [hi,ht,sq_nonneg (I-32)]
  linarith only [hk,hv,mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ k)]

#print axioms close
#print axioms big_cost

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
