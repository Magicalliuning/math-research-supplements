import LedgerDouble

/-! Positive linear functional on the second connectivity layer. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ}
def shell (R W : Edges n) (f : Edges n → ℝ) :=
  avg R W (fun X => if pair X then f X else 0)

variable {R W : Edges n} {f g : Edges n → ℝ}

lemma shell_mono (h : ∀ x ⊆ R, pair (W ∪ x) → f (W ∪ x) ≤ g (W ∪ x)) :
    shell R W f ≤ shell R W g := by
  apply FairCube.mono
  intro x hx
  split_ifs with hp
  · exact h x hx hp
  exact le_rfl

lemma shell_eq (h : ∀ X, pair X → f X = g X) : shell R W f = shell R W g := by
  exact le_antisymm (shell_mono (fun _ _ hp => (h _ hp).le))
    (shell_mono (fun _ _ hp => (h _ hp).ge))

lemma shell_add (R W : Edges n) (f g : Edges n → ℝ) :
    shell R W (fun X => f X+g X) = shell R W f + shell R W g := by
  have ha (X) : (if pair X then f X + g X else 0) =
      (if pair X then f X else 0) + (if pair X then g X else 0) := by split <;> simp
  simp only [shell,avg,ha,sum_add_distrib,add_div]

lemma shell_mul (R W : Edges n) (a : ℝ) (f : Edges n → ℝ) :
    shell R W (fun X => a * f X) = a * shell R W f := by
  have ha (X) : (if pair X then a*f X else 0) =
      a*(if pair X then f X else 0) := by split <;> simp
  simp only [shell,avg,ha,← mul_sum,mul_div_assoc]

lemma shell_sum {ι : Type*} (R W : Edges n) (T : Finset ι) (f : ι → Edges n → ℝ) :
    shell R W (fun X => ∑ i ∈ T, f i X) = ∑ i ∈ T, shell R W (f i) := by
  have ha (X) : (if pair X then ∑ i ∈ T, f i X else 0) =
       ∑ i ∈ T, if pair X then f i X else 0 := by split <;> simp_all
  simp only [shell,avg,ha,div_eq_mul_inv]
  rw [← sum_mul,sum_comm]

lemma shell_const (R W : Edges n) (a : ℝ) :
    shell R W (fun _ => a) = a * next R W := by
  have hh : shell R W (fun _ => 1) = next R W := by
    rw [next,← pair_mark]
    rfl
  simpa [hh] using shell_mul R W a (fun _ => 1)

#print axioms shell_const
#print axioms shell_sum

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
