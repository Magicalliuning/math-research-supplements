import BondCopies
import Exponential

/-! Probability of any marked separation versus that of a marked
separation with exactly two components. -/
noncomputable section
open SimpleGraph Finset FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {F : Edges n}

theorem marked_power (hc : (g F).Connected) (s : Fin n) (A : Set (Fin n)) (j : ℕ) :
    (avg F ∅ (mark (misses s A)))^(j+1) ≤
      (avg F ∅ (mark (exactly_split s A)))^j *
      avg F ∅ (fun X => (2*reverseBase j)^(regions X).card / (reverseBase j)^2) := by
  let T := marked F s A
  let P := avoid F
  have hf : ∀ i ∈ T, P i ⊆ F := fun i _ => avoid_sub _ _
  have hr : ∀ i ∈ T, (regions (P i)).card = 2 := fun i hi => (mem_marked.mp hi).2.2
  have hb := family_power s T P hf hr j
  have ha : avg F ∅ (mark (misses s A)) ≤ avg F ∅ (copies T P) := by
    apply mono
    intro X hx
    rw [empty_union]
    exact copies_cover hc hx s A
  have hq : 0 < reverseBase j := by linarith only [reverse_ge j]
  apply (pow_le_pow_left₀ (lower fun _ _ => by unfold mark; split <;> norm_num) ha (j+1)).trans
  apply hb.trans
  apply mul_le_mul
  · apply pow_le_pow_left₀
    · exact lower fun _ _ => mul_nonneg (copies_nn _ _ _ _) (level_nn _ _ _)
    exact mono fun _ _ => copies_small _ _ _ _
  · apply mono
    intro X _
    rw [yieldAt,← mul_div_assoc,mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (copies_big _ _ _ _)
      (by positivity)) (by positivity)
  · exact lower fun _ _ => mul_nonneg (copies_nn _ _ _ _) (by unfold yieldAt; positivity)
  exact pow_nonneg (lower fun _ _ => by unfold mark; split <;> norm_num) _

theorem half_marked (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (G : Graph n),
    IsHalfConnected G → ∀ s : Fin n, ∀ A : Set (Fin n),
      (avg G.edgeSet.toFinset ∅ (mark (misses s A)))^(j+1) ≤
      (avg G.edgeSet.toFinset ∅ (mark (exactly_split s A)))^j*C := by
  have hq := reverse_ge j
  obtain ⟨C,hc,h⟩ := half_powers (show 1 ≤ 2*reverseBase j by linarith)
  refine ⟨C,hc,?_⟩
  intro n G hh s A
  have hG : (g G.edgeSet.toFinset).Connected := by
    simpa [g] using half_conn hh
  apply (marked_power hG s A j).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (lower fun _ _ => by
    unfold mark; split <;> norm_num) _)
  apply le_trans _ (h s G hh)
  apply mono
  intro X _
  have ht : 0 < reverseBase j := by linarith
  exact div_le_self (by positivity) (one_le_pow₀ hq)

#print axioms marked_power
#print axioms half_marked
end OMA.S_half_connected_spanning_subgraphs.CutFlower
