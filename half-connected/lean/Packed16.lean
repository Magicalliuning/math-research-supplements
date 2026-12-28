import PackedCertificate

/-! A direct kernel check from the edge list alone. -/
open SimpleGraph Finset

namespace OMA.S_half_connected_spanning_subgraphs
open RootDP

def edges16 : List (Fin 16 × Fin 16) :=
  [(0,2),(0,5),(0,7),(0,9),(0,14),(1,2),(1,4),(1,9),(1,12),(1,15),(2,10),(2,11),(2,14),(2,15),(3,6),(3,7),(3,8),(3,10),(3,14),(4,5),(4,6),(4,7),(4,14),(5,8),(5,9),(5,15),(6,8),(6,12),(6,15),(7,13),(7,14),(8,13),(8,14),(8,15),(9,11),(10,12),(10,14),(10,15),(11,13),(12,15),(13,14)]

private def order16 : List (Fin 16) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
private def label16 (i : Fin 16) : ℕ :=
  if i.val = 0 then 0 else 2^15 + 2^(i.val-1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem packed16 : IsHalfConnected (listed edges16.toFinset) := by
  apply Words.auto_sound (L := edges16) (r := 0) (w := label16) (l := order16)
  · decide +kernel
  · have h : edges16.all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem exists16 : ∃ G : SimpleGraph (Fin 16), IsHalfConnected G :=
  ⟨_, packed16⟩

#print axioms packed16
#print axioms exists16

end OMA.S_half_connected_spanning_subgraphs
