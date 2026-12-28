import LedgerSparse

/-! All finite partially revealed edge cubes. No connectivity assumption on the original graph. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ}

lemma variance_conn (R W : Edges n) :
    variance R W (level components 1) = conn R W * (1-conn R W) := by
  rw [conn,level,var_mark]

theorem bridge_variance (s : Fin n) (R W : Edges n) :
    variance R W (level components 1) + debt (components W) (influence R W) ≤
      24*avg R W (strip components 1) := by
  induction R using Finset.strongInductionOn generalizing W with
  | _ R ih =>
    by_cases hr : (R.card:ℝ) ≤ 5*components W
    · rw [variance_conn]
      exact sparse s hr
    have hn : R.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
      (by linarith only [hr,(region_law s).unit W]))
    obtain ⟨e,he,hd⟩ := debt_pick s R W hn (le_of_not_ge hr)
    have hh := add_le_add (ih _ (erase_ssubset he) W) (ih _ (erase_ssubset he) (insert e W))
    rw [← mul_add,FairCube.split W (strip components 1) he] at hh
    linarith only [hh,hd,split_var W (level components 1) he]

theorem bridge_bound (s : Fin n) (R W : Edges n) :
    conn R W * (1-conn R W) + 2 * influence R W ^ 2 / (5 * components W) ≤
      24*next R W := by
  rw [← variance_conn]
  exact bridge_variance s R W

#print axioms bridge_bound

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
