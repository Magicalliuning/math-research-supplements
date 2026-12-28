import LedgerPowers
import LedgerExtra
import LedgerJensen
import LedgerEntropy

/-! When sufficiently many original components are present, control the probability ratio directly. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W : Edges n}
theorem affine (s : Fin n) (hk : 2 < (regions W).card)
    (hr : (R.card:ℝ) ≤ 5*components W)
    (hb : 0 < next R W) (hq : 4*next R W ≤ conn R W) :
    (4*components W-15)*conn R W ≤ (4*components W+30*ell (regions W).card)*next R W := by
  have hh := (score_budget s R W hk).trans (code_room _)
  have hz := priced hb hh
  rw [score_identity] at hz
  have hu := penalty_nonneg R W
  have ha : influence R W ≤ weighted R W :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) hu)
  exact squeeze hb hq ((cube_entropy s R W).trans (mul_le_mul_of_nonneg_right ha
    (log_pos (by norm_num)).le)) hz (sparse_price s R W (by omega) hr)

theorem medium (s : Fin n) (hk : 71 ≤ (regions W).card) (hk' : (regions W).card < 144)
    (hr : (R.card:ℝ) ≤ 5*components W) (hb : 0 < next R W) :
    conn R W ≤ 35/2 * next R W := by
  by_cases hq : 4*next R W ≤ conn R W
  · have hh := affine s (by omega) hr hb hq
    rw [ell,max_eq_right (by omega),Nat.cast_ofNat] at hh
    have ht : 71 ≤ components W := by unfold components; exact_mod_cast hk
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 4*components W-15)
    linarith only [hh,mul_le_mul_of_nonneg_right ht hb.le,hb]
  linarith only [hb,hq]

theorem large (s : Fin n) (hk : 144 ≤ (regions W).card)
    (hr : (R.card:ℝ) ≤ 5*components W) (hb : 0 < next R W) :
    conn R W ≤ 9 * next R W := by
  by_cases hq : 4*next R W ≤ conn R W
  · have hh := affine s (by omega) hr hb hq
    rw [ell,max_eq_left (by omega),Nat.cast_add,Nat.cast_one] at hh
    have ht : 144 ≤ components W := by unfold components; exact_mod_cast hk
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 4*components W-15)
    unfold components at *
    linarith only [hh,mul_le_mul_of_nonneg_right ht hb.le,hb]
  linarith only [hb,hq]

#print axioms affine
#print axioms medium
#print axioms large

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
