import Arc
import AllEffects

/-! All-effect inequality on one and the remaining eight negative parts.
The complementary effect can be taken to be the exact negative spectral flag.
The application to the whole spectrum needs no assumptions on multiplicities. -/
noncomputable section
open Matrix
open scoped ComplexOrder Real
namespace Qutrit.U126

def tailWeight (w : Spec) (i : Fin 9) : ℝ := if i = 0 then 0 else negPart w i
def tailLoss (w : Spec) : ℝ := ∑ i, tailWeight w i

def takeNeg (w : Spec) (i : Fin 9) : ℝ := if i ≠ 0 ∧ w i < 0 then 1 else 0

theorem sum_tail (w : Spec) : (∑ i, takeNeg w i * w i) = -tailLoss w := by
  unfold tailLoss
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i = 0
  · simp [he,takeNeg,tailWeight]
  rcases le_or_gt 0 (w i) with h|h
  · simp [he,takeNeg,tailWeight,negPart,not_lt.mpr h,max_eq_left (neg_nonpos.mpr h)]
  · simp [he,takeNeg,tailWeight,negPart,h,max_eq_right (neg_nonneg.mpr h.le)]

theorem flag_effect {V : Frame} (hv : Unitary V) (w : Spec) :
    (orbit V (takeNeg w)).PosSemidef ∧
    (1 - outer (V.col 0) - orbit V (takeNeg w)).PosSemidef := by
  have hp (i : Fin 9) : (outer (V.col i)).PosSemidef := posSemidef_vecMulVec_self_star _
  rw [expansion]
  constructor
  · exact posSemidef_sum _ fun i _ => (hp i).smul (by unfold takeNeg; split <;> norm_num)
  · have he : (1 : Op) - outer (V.col 0) - ∑ i, takeNeg w i • outer (V.col i) =
        ∑ i, ((1 : ℝ) - (if i = 0 then 1 else 0) - takeNeg w i) • outer (V.col i) := by
      simp only [sub_smul,ite_smul,one_smul,zero_smul,Finset.sum_sub_distrib,full_frame hv]
      simp
    rw [he]
    apply posSemidef_sum
    intro i _
    apply (hp i).smul
    unfold takeNeg
    split_ifs <;> norm_num; grind

theorem all_negative {V : Frame} (hv : Unitary V) {w : Spec} (hw : total w = 1)
    (hb : Block V w) {b : ℝ} (h : 0 ≤ b) (h' : b ≤ 1) :
    (2-b^2)*(-w 0) + b*tailLoss w ≤ 1 := by
  have he : star (V.col 0) ⬝ᵥ V.col 0 = 1 := by
    change overlap (V.col 0) (V.col 0) = 1
    rw [overlap_matrix,hv.1,one_apply_eq]
  obtain ⟨hp,hc⟩ := flag_effect hv w
  have htest := (all_effects h h' he hp hc).evaluate ((block_iff V w).mp hb)
  have h1 : pairing (orbit V w) 1 = 1 := by
    change tr (orbit V w * 1) = 1
    rw [Matrix.mul_one,trace_orbit hv]
    exact hw
  have h0 : pairing (orbit V w) (outer (V.col 0)) = w 0 :=
    congrFun (exact_prices hv w) 0
  rw [map_add,map_add,map_smul,map_smul,h1,h0,spectral_equal hv,sum_tail,smul_eq_mul,smul_eq_mul] at htest
  linarith

theorem price_tail {x w : Spec} (hx : Feasible x) (hw : total w = 1) :
    x 8 + (x 0-x 8)*w 0 - (x 1-x 8)*tailLoss w ≤ price x w := by
  have he : price x w = x 8*total w + ∑ i, (x i-x 8)*w i := by
    simp only [price,total,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  rw [he,hw,mul_one]
  have hsum : (x 0-x 8)*w 0 - (x 1-x 8)*tailLoss w ≤ ∑ i, (x i-x 8)*w i := by
    have hh : (x 0-x 8)*w 0 = ∑ i : Fin 9, if i = 0 then (x 0-x 8)*w 0 else 0 := by simp
    rw [hh,tailLoss,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = 0
    · simp [hi,tailWeight]
    have hl := hx.1 (show i ≤ (8 : Fin 9) from Fin.le_last i)
    have hu := hx.1 (by omega : (1 : Fin 9) ≤ i)
    simp only [if_neg hi,tailWeight,negPart]
    rcases le_total 0 (w i) with h|h
    · rw [max_eq_left (neg_nonpos.mpr h)]
      linarith [mul_nonneg (sub_nonneg.mpr hl) h]
    · rw [max_eq_right (neg_nonneg.mpr h)]
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h]
  linarith

theorem three_values {x : Spec} (hx : Feasible x) (h9 : 0 < x 8)
    (h2 : x 1 ≤ 2*x 8)
    (h1 : x 0*x 8 + (x 1-x 8)^2 ≤ 3*(x 8)^2) : ASep x := by
  apply (spectral_iff hx).mpr
  intro V w hv ho hw hb
  change total w = 1 at hw
  change 0 ≤ price x w
  rcases le_total 0 (w 0) with h|h
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hx.2.1 i) (h.trans (ho (Fin.zero_le i)))
  let b := (x 1-x 8)/x 8
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr (hx.1 (by decide))) h9.le
  have hb1 : b ≤ 1 := (div_le_iff₀ h9).mpr (by linarith)
  have he : b*x 8 = x 1-x 8 := div_mul_cancel₀ _ h9.ne'
  have ha : x 0-x 8 ≤ (2-b^2)*x 8 := by
    have ht := congrArg (fun k => k^2) he
    apply le_of_mul_le_mul_right _ h9
    linarith
  have hcost := all_negative hv hw hb hb0 hb1
  have hu := mul_le_mul_of_nonneg_left hcost h9.le
  have htail := congrArg (fun k => k*tailLoss w) he
  linarith only [price_tail hx hw,hu,htail,mul_le_mul_of_nonpos_right ha h]

theorem curve126 {x : Spec} (hx : Feasible x)
    (h23 : x 1 = x 2) (h49 : x 3 = x 8) : ASep x := by
  rcases (hx.2.1 8).eq_or_lt with h|h
  · exact singular hx h.symm
  have he (i : Fin 9) (hi : 3 ≤ i) : x i = x 8 :=
    le_antisymm ((hx.1 hi).trans_eq h49) (hx.1 (Fin.le_last i))
  let z : V := ![x 8,x 8,x 1-x 8]
  have hp := (psd_iff hx.2.2.1.1).mp hx.2.2.1 z
  have hq : z ⬝ᵥ (H x 5 6 *ᵥ z) =
      2*x 8 * (3*(x 8)^2-x 0*x 8-(x 1-x 8)^2) := by
    simp [z,H,mulVec,dotProduct,Fin.sum_univ_three,h49,← h23,he 4 (by decide),he 5 (by decide),
      he 6 (by decide),he 7 (by decide)]
    ring!
  rw [hq] at hp
  have ht := nonneg_of_mul_nonneg_right hp (by positivity : 0 < 2*x 8)
  have h2 : x 1 ≤ 2*x 8 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right (hx.1 (by decide : (0 : Fin 9) ≤ 1)) h.le]
  exact three_values hx h h2 (by linarith)

#print axioms all_negative
#print axioms three_values
#print axioms curve126
end Qutrit.U126
