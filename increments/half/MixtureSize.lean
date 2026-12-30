import MixtureRange
import MatchPresentation

namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Stars
open scoped Classical

set_option maxRecDepth 5000
set_option maxHeartbeats 2600000

theorem outside_majority {r t k : ℕ} (hr : 4≤r) (ht : r≤t)
    {G : SimpleGraph (Fin (r+t))} {x y : Fin k → Fin (r+t)}
    (h : Rows G (old r t) x y) (hd : denseSide (r:=r) (t:=t) G) :
    ¬IsHalfConnected G := by
  by_cases hu : 11≤r
  · exact large_reject h hd hu ht
  have e : r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases he : t=4
    · subst t;exact corner hd
    exact bands h hd hr (show 5≤t by omega) (by decide : 0<2^80) 5 7 10
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact bands h hd hr ht (by decide : 0<2^80) 7 12 21
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact bands h hd hr ht (by decide : 0<2^80) 10 25 44
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact bands h hd hr ht (by decide : 0<2^80) 14 30 88
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact bands h hd hr ht (by decide : 0<2^80) 16 36 177
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact bands h hd hr ht (by decide : 0<2^80) 18 40 354
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact bands h hd hr ht (by decide : 0<2^80) 20 44 709
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms outside_majority
end OMA.S_half_connected_spanning_subgraphs.Clone

namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset Stars
open scoped Classical

theorem majority_matching {r t : ℕ} (hr : 4≤r) (ht : r≤2*t) (G : SimpleGraph (Fin r)) :
    ¬IsHalfConnected (MatchingJoin.joinMatching G t) :=
  outside_majority hr ht (match_rows G t) (all_tips G)

#print axioms majority_matching
end OMA.S_half_connected_spanning_subgraphs.Clone
