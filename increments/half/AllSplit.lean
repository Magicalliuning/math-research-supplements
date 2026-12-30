import JoinCases
import SplitMod24

/-! Complete the previous split-graph exclusions for every base order
at least four. The large-independent-side argument works for any base. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Joins
open scoped Classical

theorem independent_side {r k : ℕ} (hr : 11≤r) (hk : r≤k) (G : SimpleGraph (Fin r)) :
    ¬IsHalfConnected (joinInd G k) := large_independent hr hk G

theorem split_exclusion {r : ℕ} (hr : 4≤r) (k : ℕ) :
    ¬IsHalfConnected (joinInd (⊤ : SimpleGraph (Fin r)) k) := by
  by_cases h : 11≤r
  · rcases le_or_gt r k with hk|hk
    · exact independent_side h hk _
    exact SplitClique.split_conn_gt_half (by omega) hk
  exact SplitMod24.split_mod24_not_half hr (by omega)

#print axioms independent_side
#print axioms split_exclusion
end OMA.S_half_connected_spanning_subgraphs.PowerTable
