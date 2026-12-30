import LedgerLocal

/-! Two components with a prescribed side. This definition also works on a partially exposed cube. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

open BitEntropy
variable {n : ℕ} {R W : Edges n} {S : Set (Fin n)}

def pair (W : Edges n) := (regions W).card = 2
def flank (S : Set (Fin n)) (W : Edges n) := pair W ∧ S ∈ regions W
def prob (R W : Edges n) (S : Set (Fin n)) := avg R W (mark (flank S))

lemma pair_iff (W : Edges n) :
    pair W ↔ (1 < components W ∧ components W ≤ 1+1) := by
  unfold pair components
  norm_cast
  omega

lemma pair_mark : mark (pair (n := n)) = strip components 1 := by
  unfold strip
  rw [show pair (n := n) = (fun W => 1 < components W ∧ components W ≤ 1+1) from
    funext fun W => propext (pair_iff W)]

lemma prob_nonneg (R W : Edges n) (S : Set (Fin n)) :
    0 ≤ prob R W S := (mark_bounds _ _ _).1

lemma prob_cap (R W : Edges n) (S : Set (Fin n)) :
    conn R W + prob R W S ≤ 1 := by
  unfold conn prob
  have hh : avg R W (fun X => level components 1 X + mark (flank S) X) ≤ 1 := by
    apply upper
    intro x _
    unfold level mark
    split_ifs with h k k
    · exact (not_lt_of_ge h ((pair_iff _).mp k.1).1).elim
    all_goals norm_num
  simpa only [avg,sum_add_distrib,add_div] using hh

lemma empty_flank (h : flank S W) (R : Edges n) :
    conn R W ≤ (2^R.card-1) * prob R W S := by
  have h0 : (1:ℝ) ≤ cnt R W (flank S) := by
    have hp : (cells R W (flank S)).Nonempty :=
      ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa using h⟩⟩
    unfold cnt
    exact_mod_cast (show 1 ≤ (cells R W (flank S)).card from card_pos.mpr hp)
  have hh : 1 ≤ 2^R.card * prob R W S := by
    rw [prob,avg_mark,mul_div_cancel₀ _ (by positivity)]
    exact h0
  linarith only [prob_cap R W S,hh]

#print axioms empty_flank

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
