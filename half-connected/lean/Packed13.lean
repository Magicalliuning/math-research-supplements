import PackedCertificate

/-! A direct kernel check from the edge list alone. -/
open SimpleGraph Finset

namespace OMA.S_half_connected_spanning_subgraphs
open RootDP

def edges13 : List (Fin 13 × Fin 13) :=
  [(0,1),(0,2),(0,5),(1,2),(1,4),(1,5),(1,7),(1,10),(2,3),(2,4),(2,9),(2,11),(2,12),(3,8),(3,10),(3,12),(4,5),(4,7),(4,9),(4,10),(5,8),(5,9),(5,11),(6,7),(6,9),(6,11),(6,12),(7,11),(8,12),(9,10),(10,11),(11,12)]

private def order13 : List (Fin 13) := [1,2,3,4,5,6,7,8,9,10,11,12]
private def label13 (i : Fin 13) : ℕ :=
  if i.val = 0 then 0 else 2^12 + 2^(i.val-1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem packed13 : IsHalfConnected (listed edges13.toFinset) := by
  apply Words.auto_sound (L := edges13) (r := 0) (w := label13) (l := order13)
  · decide +kernel
  · have h : edges13.all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem exists13 : ∃ G : SimpleGraph (Fin 13), IsHalfConnected G :=
  ⟨_, packed13⟩

#print axioms packed13
#print axioms exists13

end OMA.S_half_connected_spanning_subgraphs
