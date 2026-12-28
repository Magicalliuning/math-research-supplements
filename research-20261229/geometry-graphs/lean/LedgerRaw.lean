import LedgerPowers
import LedgerExtra

/-! A linear upper bound on the first width moment, plus the square-root bound for small graphs. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ}

theorem raw (s : Fin n) (R W : Edges n) :
    influence R W ≤ (components W + 4) * next R W + 1/32 := by
  let k := (regions W).card
  have hh : shell R W (fun X => (breadth s R X:ℝ)) ≤
      shell R W (fun X => ((k:ℝ)+4) + (1/(32*2^k))*2^breadth s R X) :=
    shell_mono fun _ _ _ => power_line _ _
  rw [width_identity,shell_add,shell_const,shell_mul] at hh
  have ha := mul_le_mul_of_nonneg_left (raw_budget s R W) (show 0 ≤ (1:ℝ)/(32*2^k) by positivity)
  have he : 1/(32*2^k)*(2:ℝ)^k = 1/32 := by field_simp
  change (1:ℝ)/(32*2^k)*_ ≤ 1/(32*2^k)*2^k at ha
  rw [he] at ha
  exact hh.trans (add_le_add le_rfl ha)

theorem early (s : Fin n) (R W : Edges n) :
    conn R W * (1-conn R W) ≤ sqrt R.card * next R W := by
  rw [conn,level,← var_mark]
  rcases R.eq_empty_or_nonempty with rfl|hne
  · simp [variance,mark]
  have hh := layer_var s W R (by norm_num : (0:ℝ) ≤ 1) (card_pos.mpr hne)
  simpa [next,level,cost] using hh

#print axioms raw
#print axioms early

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
