import Spectral

/-! Two largest eigenvalues against an effect with a trace cap and
an operator cap. The proof keeps the actual complex frame. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Qutrit.TwoCap

def Capped (Q : Op) (a b : ℝ) : Prop :=
  Q.PosSemidef ∧ (a • (1 : Op) - Q).PosSemidef ∧ Q.trace.re ≤ a+b

theorem symm_price (P Q : Op) : pairing P Q = pairing Q P := by
  change (P*Q).trace.re = (Q*P).trace.re
  rw [trace_mul_comm]

theorem price_outer (P : Op) (z : Ket) :
    pairing P (outer z) = (star z ⬝ᵥ (P *ᵥ z)).re := by
  change (P*outer z).trace.re = _
  rw [outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem positive_prices {P : Op} (h : P.PosSemidef) (U : Frame) (i : Fin 9) :
    0 ≤ prices (pairing P) U i := by
  unfold prices
  rw [price_outer]
  exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg _)).1

theorem sum_prices (P : Op) {U : Frame} (hu : Unitary U) :
    (∑ i, prices (pairing P) U i) = P.trace.re := by
  simp only [prices,← map_sum,full_frame hu]
  change (P * 1).trace.re = _
  rw [Matrix.mul_one]

theorem top_cap {Q : Op} {a b : ℝ} (h : Capped Q a b) {V : Frame} (hv : Unitary V)
    (i : Fin 9) : prices (pairing Q) V i ≤ a := by
  have hh := positive_prices h.2.1 V i
  have he : star (V.col i) ⬝ᵥ V.col i = 1 := by
    change overlap (V.col i) (V.col i) = _
    rw [overlap_matrix,hv.1,one_apply_eq]
  unfold prices at hh ⊢
  rw [price_outer,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,he,Complex.sub_re,Complex.real_smul,mul_one,Complex.ofReal_re] at hh
  rw [price_outer]
  exact sub_nonneg.mp hh

theorem low {V : Frame} (hv : Unitary V) {w : Spec} (hw : Monotone w)
    {P : Op} (hp : P.PosSemidef) :
    w 0 * P.trace.re ≤ pairing P (orbit V w) := by
  rw [eval_orbit,← sum_prices P hv,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hw (Fin.zero_le i)) (positive_prices hp _ i)

theorem high {V : Frame} (hv : Unitary V) {w : Spec} (hw : Monotone w)
    (hn : 0 ≤ w 7) {Q : Op} {a b : ℝ} (hq : Capped Q a b) :
    pairing Q (orbit V w) ≤ a * w 8 + b * w 7 := by
  let f := prices (pairing Q) V
  have hi (i : Fin 9) : w i*f i ≤ w 7*f i +
      (if i = 8 then (w 8-w 7)*f 8 else 0) := by
    by_cases he : i = 8
    · rw [he,if_pos rfl]
      exact le_of_eq (by ring)
    rw [if_neg he,add_zero]
    exact mul_le_mul_of_nonneg_right (hw (show i ≤ 7 by omega)) (positive_prices hq.1 V i)
  rw [eval_orbit]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  have ht : (∑ i, f i) ≤ a+b := (sum_prices Q hv).trans_le hq.2.2
  have hm : f 8 ≤ a := top_cap hq hv _
  have hd : 0 ≤ w 8-w 7 := sub_nonneg.mpr (hw (by decide))
  linarith only [mul_le_mul_of_nonneg_left ht hn,mul_le_mul_of_nonneg_left hm hd]

#print axioms positive_prices
#print axioms top_cap
#print axioms low
#print axioms high
end Qutrit.TwoCap
