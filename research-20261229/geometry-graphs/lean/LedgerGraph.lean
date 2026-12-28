import LedgerProof
import FanBridge

/-! Statements in the original simple-graph problem, including a strict numerical lower bound. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {G : Graph n}

lemma initial_size (n : ℕ) : components (∅ : Edges n) = n := by
  have hi : Function.Injective (fun u : Fin n => side u (g ∅)) := by
    intro i j he
    simp only [side_empty,Set.singleton_eq_singleton_iff] at he
    exact he
  rw [components,regions,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem graph_bound (s : Fin n) (G : Graph n) :
    let c := (connectingCount G:ℝ) / 2^G.edgeSet.ncard
    let I := influence G.edgeSet.toFinset ∅
    c * (1-c) + 2*I^2 / (5*n) ≤ 24*(((allTwo G s).ncard:ℝ) / 2^G.edgeSet.ncard) := by
  have hh := bridge_bound s G.edgeSet.toFinset ∅
  rw [conn,next,one_prob G s,two_prob G s,initial_size] at hh
  exact hh

theorem half_bridge (s : Fin n) (h : IsHalfConnected G) :
    1/96 + influence G.edgeSet.toFinset ∅ ^ 2 / (60*(n:ℝ)) ≤
      ((allTwo G s).ncard:ℝ) / 2^G.edgeSet.ncard := by
  have hh := graph_bound s G
  dsimp only at hh
  have hc := half_prob h s
  rw [one_prob G s] at hc
  rw [hc] at hh
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt s.isLt)
  field_simp at hh ⊢
  linarith only [hh]

theorem half_influence (s : Fin n) (h : IsHalfConnected G) :
    (1:ℝ)/2 ≤ influence G.edgeSet.toFinset ∅ := by
  have hh := cube_entropy s G.edgeSet.toFinset ∅
  unfold conn at hh
  rw [half_prob h s,log_div (by norm_num) (by norm_num),log_one] at hh
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
  linarith only [hh]

theorem half_enhanced (s : Fin n) (h : IsHalfConnected G) :
    1/96 + 1/(240*(n:ℝ)) ≤ ((allTwo G s).ncard:ℝ) / 2^G.edgeSet.ncard := by
  apply le_trans _ (half_bridge s h)
  apply add_le_add le_rfl
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt s.isLt)
  have hh := pow_le_pow_left₀ (by norm_num) (half_influence s h) 2
  field_simp
  linarith only [hh]

theorem half_lower (s : Fin n) (h : IsHalfConnected G) :
    2^G.edgeSet.ncard < 96 * (allTwo G s).ncard := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt s.isLt)
  have hh := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (half_enhanced s h)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at hh
  rw [one_mul,mul_comm _ (96:ℝ)] at hh
  exact_mod_cast hh

#print axioms graph_bound
#print axioms half_bridge
#print axioms half_enhanced
#print axioms half_lower

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
