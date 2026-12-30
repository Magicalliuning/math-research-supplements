import SmallJoinBands
import TinyJoins
import JoinCases
import CrossingRank
import JoinObstruction

/-! H joined to an independent side at least as large as H. The base graph
has no regularity, coloring or connectivity requirement. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset Stars Joins FairStates Tune
open scoped Classical
variable {r k : ℕ}

theorem two_more (hk : 2≤k) (G : SimpleGraph (Fin 2)) : ¬IsHalfConnected (full G k) := by
  intro h
  have hl := ((half _).mp h).symm.le.trans (window G 0 k).2
  have he : k=2 := by
    by_contra hn
    have hh := hl.trans (pow_le_pow_of_le_one (keep_ge 2) (keep_le 2) (show 3≤k by omega))
    norm_num [keep,step] at hh
  subst k
  have hh := Opposite.partition_floor (by decide : 4≤2+2) h
    (show Function.Surjective (id : Fin (2+2) → Fin (2+2)) from Function.surjective_id)
  have ho : Opposite.outside (full G 2) id=full G 2 := by
    ext i j
    exact ⟨fun e => e.1,fun e => ⟨e,e.ne⟩⟩
  rw [ho,Nat.card_fin] at hh
  have hs := Set.ncard_le_ncard (edgeSet_mono
    (show G≤(⊤ : SimpleGraph (Fin 2)) from le_top))
  rw [top_edge_card] at hs
  change 6 ≤ (joinInd G 2).edgeSet.ncard at hh
  rw [joinInd_edge_card] at hh
  omega

theorem independent_majority (hr : 2≤r) (hk : r≤k) (G : SimpleGraph (Fin r)) :
    ¬ IsHalfConnected (joinInd G k) := by
  by_cases h : 11≤r
  · exact large_independent h hk G
  have e : r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_more hk G
  · exact three_more hk G
  · by_cases he : k=4
    · subst k;exact four_four G
    exact base4 (by omega) G
  · exact base5 hk G
  · exact base6 hk G
  · exact base7 hk G
  · exact base8 hk G
  · exact base9 hk G
  exact base10 hk G

#print axioms two_more
#print axioms independent_majority
end OMA.S_half_connected_spanning_subgraphs.PowerTable
