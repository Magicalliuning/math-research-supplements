import CenteredWedge
import SpreadRatio

/-! A strengthened pointwise sufficient condition for the full price
test. The spectral comparison uses only H x 6 5. Compare the WEDGE
argument of Y. Yu, E4 (Zenodo 25777180). -/
noncomputable section
namespace Qutrit.Ranges
open Qutrit.CommonList

theorem quarter_gain {A B C : ℝ} (hp : C ≤ 4*A*B) (hs : C ≤ 2*A^2) :
    9/8*C ≤ (A+B)^2 := by
  linarith only [hp,hs,sq_nonneg (A/2-B)]

theorem wide_cost {x : Spec} (ho : Antitone x) (h8 : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef)
    {c M : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/96) (hM : 0 ≤ M) (hM' : M ≤ 1)
    (hr : (32*c)^2*M ≤ 81*(1-M)) :
    spread x*((1+c)*M*(1-M)) ≤ (average x*(1-M)+x 8*M)^2 := by
  have hs := sub_nonneg.mpr hM'
  have hh := mul_nonneg hM hs
  have hv := spread_nn x
  rcases le_total (32*c*average x) (9*(x 0-x 7)) with h|h
  · have he := mul_le_mul_of_nonneg_right (ratio_payment ho h8 hp hc hc' h) hh
    linarith only [he,sq_nonneg (average x*(1-M)-x 8*M)]
  have hu : 0 ≤ x 0-x 7 := sub_nonneg.mpr (ho (by decide))
  have h7 := h8.trans (ho (by decide : (7 : Fin 9) ≤ 8))
  have hq := pow_le_pow_left₀ (mul_nonneg (by norm_num) hu) h 2
  have hd : spread x*M ≤ 2*average x^2*(1-M) := by
    linarith only [mul_le_mul_of_nonneg_right hq hM,
      mul_le_mul_of_nonneg_right hr (sq_nonneg (average x)),
      mul_le_mul_of_nonneg_right (spread_two ho h7) hM]
  have he : spread x*M*(1-M) ≤ 2*(average x*(1-M))^2 := by
    linarith only [mul_le_mul_of_nonneg_right hd hs]
  have he' : spread x*M*(1-M) ≤ 4*(average x*(1-M))*(x 8*M) := by
    linarith only [mul_le_mul_of_nonneg_right (spread_four ho h8 hp) hh]
  have hl : 1+c ≤ 9/8 := by linarith only [hc']
  linarith only [quarter_gain he' he,
    mul_le_mul_of_nonneg_right hl (mul_nonneg hv hh)]

theorem amplified_list {x w : Spec} (ho : Antitone x) (h8 : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) (ht : (∑ i, w i) = 1)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/96)
    (hr : (32*c)^2*w 8 ≤ 81*(1-w 8))
    (hw : spread w ≤ (1+c)*w 8*(1-w 8)) :
    0 ≤ ∑ i, x i*w i := by
  have hm : 0 ≤ average x := div_nonneg
    (Finset.sum_nonneg fun i _ => h8.trans (ho (Fin.le_last i.castSucc))) (by norm_num)
  have hq : 0 ≤ w 8*(1-w 8) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 1+c by positivity)
    rw [← mul_assoc]
    exact (spread_nn w).trans hw
  have hM : 0 ≤ w 8 := by linarith only [hq,sq_nonneg (w 8)]
  have hM' : w 8 ≤ 1 := by linarith only [hq,sq_nonneg (w 8-1)]
  have he := (centered_sq x w).trans ((mul_le_mul_of_nonneg_left hw (spread_nn x)).trans
    (wide_cost ho h8 hp hc hc' hM hM' hr))
  have h := le_of_sq_le_sq (show (-centered x w)^2 ≤
      (average x*(1-w 8)+x 8*w 8)^2 by rwa [neg_sq])
    (add_nonneg (mul_nonneg hm (sub_nonneg.mpr hM')) (mul_nonneg h8 hM))
  rw [centered_id] at h
  rw [trace_split] at ht
  linear_combination h - average x * ht

theorem amplified_valid {w : Spec} (ht : (∑ i, w i) = 1)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/96)
    (hr : (32*c)^2*w 8 ≤ 81*(1-w 8))
    (hw : (∑ i, w i^2) ≤ w 8 + (1-w 8)^2/8 + c*w 8*(1-w 8)) :
    Valid (prefixFee w) := by
  have hh : spread w ≤ (1+c)*w 8*(1-w 8) := by
    rw [moment_split] at hw
    have h := trace_split w
    rw [ht] at h
    rw [show average w = (1-w 8)/8 by linarith] at hw
    linarith only [hw]
  intro x hx
  have h := amplified_list hx.1 (hx.2.1 8) hx.2.2.2 ht hc hc' hr hh
  rwa [prefix_price x ht,sub_nonneg] at h

theorem uniform_gain {w : Spec} (ht : (∑ i, w i) = 1)
    (hM : w 8 ≤ 729/730)
    (hw : (∑ i, w i^2) ≤ w 8 + (1-w 8)^2/8 + 1/96*w 8*(1-w 8)) :
    Valid (prefixFee w) :=
  amplified_valid ht (by norm_num) le_rfl (by linarith only [hM]) hw

#print axioms quarter_gain
#print axioms wide_cost
#print axioms amplified_list
#print axioms amplified_valid
#print axioms uniform_gain
end Qutrit.Ranges
