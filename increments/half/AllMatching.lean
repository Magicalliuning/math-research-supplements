import MatchPresentation
import MixedWindows

/-! The complete clique-matching exclusion. Retention on every edge of
the matching, between sides and inside the core is fair. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Stars Joins MatchingJoin
open scoped Classical
variable {r t : ℕ}

theorem arbitrary_matching (hr : 5≤r) (ht : r≤t) (G : SimpleGraph (Fin r)) :
    ¬ IsHalfConnected (joinMatching G t) :=
  paired_exclusion hr ht (match_rows G t) (tip r (2*t)) (all_tips G)

theorem complete_matching (hr : 4≤r) (t : ℕ) :
    ¬ IsHalfConnected (joinMatching (⊤ : SimpleGraph (Fin r)) t) := by
  by_cases h : 7≤r
  · rcases le_or_gt r t with ht|ht
    · exact arbitrary_matching (by omega) ht _
    exact matching_conn_gt_half h ht
  apply matching_mod12_not_half hr
  have he : r=4 ∨ r=5 ∨ r=6 := by omega
  rcases he with rfl|rfl|rfl <;> decide

#print axioms arbitrary_matching
#print axioms complete_matching
end OMA.S_half_connected_spanning_subgraphs.Clone
