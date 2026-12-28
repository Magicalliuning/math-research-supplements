import PackedCertificate

/-! A direct kernel check from the edge list alone. -/
open SimpleGraph Finset

namespace OMA.S_half_connected_spanning_subgraphs
open RootDP

def edges14 : List (Fin 14 × Fin 14) :=
  [(0,3),(0,4),(0,7),(0,10),(1,2),(1,3),(1,5),(1,10),(1,11),(1,12),(2,6),(2,9),(2,11),(3,5),(3,13),(4,8),(4,9),(4,12),(4,13),(5,11),(5,13),(6,8),(6,11),(6,12),(6,13),(7,9),(7,10),(7,13),(8,9),(8,13),(9,11),(9,13),(10,12),(12,13)]

private def order14 : List (Fin 14) := [1,2,3,4,5,6,7,8,9,10,11,12,13]
private def label14 (i : Fin 14) : ℕ :=
  if i.val = 0 then 0 else 2^13 + 2^(i.val-1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem packed14 : IsHalfConnected (listed edges14.toFinset) := by
  apply Words.auto_sound (L := edges14) (r := 0) (w := label14) (l := order14)
  · decide +kernel
  · have h : edges14.all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem exists14 : ∃ G : SimpleGraph (Fin 14), IsHalfConnected G :=
  ⟨_, packed14⟩

#print axioms packed14
#print axioms exists14

end OMA.S_half_connected_spanning_subgraphs
