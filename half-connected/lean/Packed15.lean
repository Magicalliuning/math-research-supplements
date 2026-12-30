import PackedCertificate

/-! A direct kernel check from the edge list alone. -/
open SimpleGraph Finset

namespace OMA.S_half_connected_spanning_subgraphs
open RootDP

def edges15 : List (Fin 15 × Fin 15) :=
  [(0,1),(0,6),(0,10),(0,11),(0,12),(0,13),(1,2),(1,8),(2,9),(2,10),(2,13),(2,14),(3,5),(3,7),(3,9),(3,14),(4,8),(4,9),(4,12),(4,14),(5,6),(5,7),(5,11),(5,13),(5,14),(6,7),(6,10),(7,9),(7,10),(7,11),(8,11),(8,13),(8,14),(9,11),(11,12),(11,13),(12,13),(13,14)]

private def order15 : List (Fin 15) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def label15 (i : Fin 15) : ℕ :=
  if i.val = 0 then 0 else 2^14 + 2^(i.val-1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem packed15 : IsHalfConnected (listed edges15.toFinset) := by
  apply Words.auto_sound (L := edges15) (r := 0) (w := label15) (l := order15)
  · decide +kernel
  · have h : edges15.all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem exists15 : ∃ G : SimpleGraph (Fin 15), IsHalfConnected G :=
  ⟨_, packed15⟩

#print axioms packed15
#print axioms exists15

end OMA.S_half_connected_spanning_subgraphs
