import LedgerStar

/-! The sum of the local charges counts each contributing bit twice. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ}

lemma incident_price (s : Fin n) (R W : Edges n) :
    (∑ S ∈ regions W, localI R W S) = 2*influence R W := by
  have hx (S : Set (Fin n)) : cut R S = R.filter (fun e => e ∈ allcross S) := by
    ext e
    simp [cut]
  unfold localI influence total
  simp_rw [hx,sum_filter]
  rw [sum_comm,← sum_neg_distrib,mul_sum]
  apply sum_congr rfl
  intro e he
  rw [← sum_filter,sum_const,nsmul_eq_mul,incident_count]
  rcases drop_values W e with h|h
  · rw [((region_law s).layer_jump 1 W he).2.2 h]
    simp
  rw [h,mul_one]

def light (R W : Edges n) :=
  (regions W).filter (fun S => (cut R S).card ≤ 11)

lemma join_price (R W : Edges n) :
    (∑ S ∈ light R W, prob R W S) =
    ∑ S ∈ regions W, if (cut R S).card ≤ 11 then prob R W S else 0 := by
  rw [light,sum_filter]


def penalty (R W : Edges n) := ∑ S ∈ light R W, prob R W S
def weighted (R W : Edges n) := influence R W + 132 * penalty R W

lemma penalty_nonneg (R W : Edges n) : 0 ≤ penalty R W :=
  sum_nonneg (fun S _ => prob_nonneg R W S)

theorem sparse_price (s : Fin n) (R W : Edges n) (hk : 1 < (regions W).card)
    (hr : (R.card:ℝ) ≤ 5*components W) :
    2*components W*conn R W ≤ 15*weighted R W := by
  have hp (S) (h : S ∈ regions W) :
      2*(12-(cut R S).card)*conn R W ≤ 15*localI R W S +
        3960*(if (cut R S).card ≤ 11 then prob R W S else 0) := by
    split_ifs with hd
    · exact at_star s R h (proper hk h) hd
    have hx : (12:ℝ) ≤ (cut R S).card := by exact_mod_cast (show 12 ≤ (cut R S).card by omega)
    have ht : 0 ≤ conn R W := (mark_bounds _ _ _).1
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) ht,
      localI_nonneg s R W S]
  have hb := sum_le_sum hp
  rw [← sum_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_degrees,
    sum_add_distrib,← mul_sum,← mul_sum,incident_price s,← join_price] at hb
  have hl := sum_le_sum fun e (_ : e ∈ R) => ((region_law s).range W e).2
  rw [sum_const,nsmul_eq_mul,mul_one] at hl
  have ht : 0 ≤ conn R W := (mark_bounds _ _ _).1
  have hv := mul_le_mul_of_nonneg_right (hl.trans hr) ht
  unfold weighted penalty components at *
  linarith only [hv,hb]

#print axioms incident_price
#print axioms sparse_price

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
