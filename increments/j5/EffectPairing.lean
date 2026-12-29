import TailGate
import Mixture

/-! Extend the signed tail estimate to arbitrary positive contractions.
A perturbation need not commute with either distinguished projector. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace Qutrit.TailSix
open U117 U126 Wick

theorem dual_matrix {A : Op} (ha : A.IsHermitian) (ht : 0 < tr A)
    (h : ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → total w = 1 → Block V w →
        0 ≤ pairing (orbit V w) A) : Sep A := by
  have hs : tr ((tr A)⁻¹ • A) = 1 := by
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  have hn : Sep ((tr A)⁻¹ • A) := by
    apply (sep_iff_dual hs).mpr
    intro F hf h1
    obtain ⟨V,w,hv,ho,he⟩ := decompose (witness_hermitian F)
    have hw : total w = 1 := by
      rw [total,← trace_orbit hv]
      have hp : pairing (orbit V w) 1 = 1 := by
        rw [← he,herm_repr F isHermitian_one,h1]
      change tr (orbit V w * 1) = 1 at hp
      rwa [Matrix.mul_one] at hp
    have hb : Block V w := by
      apply (block_iff ..).mpr
      intro a b
      rw [← he,herm_repr F (outer_hermitian _)]
      exact hf _ _
    have hp := h V w hv ho hw hb
    rw [← he,herm_repr F ha] at hp
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr ht).le hp
  simpa only [smul_smul,mul_inv_cancel₀ ht.ne',one_smul] using Sep.scale ht.le hn

theorem diag_nonneg {R : Op} (hr : R.PosSemidef) (V : Frame) (i : Fin 9) :
    0 ≤ prices (pairing R) V i := by
  change 0 ≤ (R * outer (V.col i)).trace.re
  rw [outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact energy_nonneg hr _

theorem effect_pair {V : Frame} (hv : Unitary V) (w : Spec)
    {R : Op} (hr : R.PosSemidef) {d : ℝ} (hd : (d • (1 : Op) - R).PosSemidef) :
    -(d * (negPart w 0 + negPart w 1 + loss w)) ≤ pairing (orbit V w) R := by
  have hsum : negPart w 0 + negPart w 1 + loss w = ∑ i, negPart w i := by
    have he (i : Fin 9) :
        negPart w i = (if i = 0 then negPart w 0 else 0) + tailWeight w i := by
      by_cases hi : i = 0 <;> simp [hi,tailWeight]
    conv_rhs => arg 2; ext i; rw [he i]
    rw [Finset.sum_add_distrib,loss,tailLoss]
    simp
  rw [Schmidt.pairing_switch,eval_orbit,hsum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hl := diag_nonneg hr V i
  have hu : prices (pairing R) V i ≤ d := by
    have hh := diag_nonneg hd V i
    change 0 ≤ tr ((d • (1 : Op) - R) * outer (V.col i)) at hh
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,map_sub,map_smul,
      tr_outer,column_mass hv,smul_eq_mul,Complex.one_re,mul_one] at hh
    exact sub_nonneg.mp hh
  unfold negPart
  rcases le_total 0 (w i) with h|h
  · rw [max_eq_left (neg_nonpos.mpr h),mul_zero,neg_zero]
    exact mul_nonneg h hl
  · rw [max_eq_right (neg_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonpos_left hu h]

#print axioms dual_matrix
#print axioms effect_pair
end Qutrit.TailSix
