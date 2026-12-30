import LedgerClose
import LedgerRaw
import LedgerRatio
import LedgerTangent
import LedgerRootLog

/-! Assembly of the sparse case of the strengthened reliability bound. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W : Edges n}

lemma small_cost {k I : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 70) (hi : I^2 ≤ 5*k/4) :
    (k+4)*I ≤ 101/8*k := by
  by_cases h : 2 ≤ k
  · exact tiny_cost h hk' hi
  have hv : I ≤ 2 := by linarith only [hi,h,sq_nonneg (I-2)]
  linarith only [hk,hv,mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ k)]

theorem sparse (s : Fin n) (hr : (R.card:ℝ) ≤ 5*components W) :
    conn R W*(1-conn R W) + debt (components W) (influence R W) ≤ 24*next R W := by
  have hk := (region_law s).unit W
  have hp : 0 < components W := by linarith
  have hc : 0 ≤ conn R W ∧ conn R W ≤ 1 := mark_bounds _ _ _
  have hb : 0 ≤ next R W := (mark_bounds _ _ _).1
  obtain ⟨hi,hs,hv⟩ := span s R W
  have hj := hs.trans (mul_le_mul_of_nonneg_right hr hb)
  have ht : influence R W ^ 2 ≤ 5*components W/4 := by
    linarith only [hv,hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) R.card) (sq_nonneg (2*conn R W-1))]
  have hraw := raw s R W
  by_cases he : (regions W).card ≤ 70
  · have hk' : components W ≤ 70 := by unfold components; exact_mod_cast he
    have hu : sqrt R.card ≤ 75/4 := by
      linarith only [hr,hk',sq_sqrt (Nat.cast_nonneg (α := ℝ) R.card),sq_nonneg (sqrt R.card-75/4)]
    exact close hp hb hi hj hraw
      ((early s R W).trans (mul_le_mul_of_nonneg_right hu hb)) (small_cost hk hk' ht) (by norm_num)
  rcases hb.eq_or_lt with hz|hb'
  · have he := early s R W
    rw [← hz,mul_zero] at he hs
    rw [← hz,le_antisymm hs hi,debt]
    simpa using he
  have hle : conn R W*(1-conn R W) ≤ conn R W := by
    linarith only [sq_nonneg (conn R W)]
  by_cases hm : (regions W).card < 144
  · have hk₁ : 71 ≤ components W := by
      unfold components
      exact_mod_cast (show 71 ≤ (regions W).card by omega)
    have hk₂ : components W ≤ 144 := by unfold components; exact_mod_cast hm.le
    exact close hp hb hi hj hraw (hle.trans (medium s (by omega) hm hr hb'))
      (middle_cost hk₁ hk₂ ht) (by norm_num)
  have hk₁ : 144 ≤ components W := by unfold components; exact_mod_cast le_of_not_gt hm
  have hh : influence R W ≤ 37 := by
    rcases hc.1.eq_or_lt with hz|hc'
    · rw [← hz,zero_mul,mul_zero] at hv
      linarith only [hv,sq_nonneg (influence R W-1)]
    exact influence_bound hc' hc.2 hv hr (log_bound s hr hc')
  exact close hp hb hi hj hraw (hle.trans (large s (by omega) hr hb'))
    (big_cost hk₁ ht hh) (by norm_num)

#print axioms sparse

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
