import LedgerRoot

/-! Average degree below ten forces exponential decay of the connection probability. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W : Edges n}

theorem log_bound (s : Fin n) (h : (R.card:ℝ) ≤ 5*components W) (hc : 0 < conn R W) :
    components W ≤ 11 - 1024*log (conn R W) := by
  let a := fun S : Set (Fin n) => (((cut R S).card:ℝ)-11)/1024
  have ha (S : Set (Fin n)) : shield R S ≤ exp (a S) := by
    have ht := integer_line (r := 10) (d := (cut R S).card)
    norm_num at ht
    refine le_trans ?_ (add_one_le_exp _)
    unfold shield a
    rw [one_div]
    linarith only [ht]
  have hh := (product_bound s R W).trans (prod_le_prod
    (fun S _ => shield_nonneg R S) (fun S _ => ha S))
  rw [← Real.exp_sum] at hh
  have hx := log_le_log hc hh
  rw [Real.log_exp] at hx
  have hs : (∑ S ∈ regions W, a S) ≤ -components W/1024 := by
    have hl := sum_le_sum fun e (_ : e ∈ R) => ((region_law s).range W e).2
    rw [sum_const,nsmul_eq_mul,mul_one] at hl
    unfold a
    simp only [div_eq_mul_inv]
    rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_degrees,← div_eq_mul_inv]
    change (2*∑ e ∈ R, drop components W e - components W*11)/1024 ≤ _
    linarith only [h,hl]
  rw [← sum_erase_add _ a (here W s)] at hs
  have ho : -11/1024 ≤ a (side s (g W)) := by
    unfold a
    linarith only [Nat.cast_nonneg (α := ℝ) (cut R (side s (g W))).card]
  linarith only [hx,hs,ho]

#print axioms log_bound

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
