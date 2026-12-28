import ShiftMasks


/-! A direct kernel check from the edge list alone. -/
open SimpleGraph Finset

namespace OMA.S_half_connected_spanning_subgraphs
open RootDP

def edges13b : List (Fin 13 × Fin 13) :=
  [(0,1),(0,2),(0,5),(0,6),(0,9),(0,10),(1,2),(1,3),(1,8),(1,10),(2,7),(2,8),(2,9),(2,10),(3,4),(3,10),(4,6),(4,7),(4,8),(5,8),(5,10),(5,11),(6,7),(6,11),(6,12),(7,8),(7,9),(7,11),(8,11),(8,12),(9,12),(10,11)]

private def order13b : List (Fin 13) := [1,2,3,4,5,6,7,8,9,10,11,12]
private def label13b (i : Fin 13) : ℕ :=
  if i.val = 0 then 0 else 2^12 + 2^(i.val-1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem packed13b : IsHalfConnected (listed edges13b.toFinset) := by
  apply Words.auto_sound (L := edges13b) (r := 0) (w := label13b) (l := order13b)
  · decide +kernel
  · have h : edges13b.all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Words.auto, Words.validate, Words.guess, Words.support_shift, Words.bulk_shift]
    decide +kernel

theorem exists13b : ∃ G : SimpleGraph (Fin 13), IsHalfConnected G :=
  ⟨_, packed13b⟩

#print axioms packed13b
#print axioms exists13b

end OMA.S_half_connected_spanning_subgraphs


/-! A direct kernel check from the edge list alone. -/
open SimpleGraph Finset

namespace OMA.S_half_connected_spanning_subgraphs
open RootDP

def edges13c : List (Fin 13 × Fin 13) :=
  [(0,2),(0,4),(0,6),(0,7),(0,9),(0,12),(1,5),(1,6),(1,8),(1,9),(2,8),(2,9),(2,11),(3,7),(3,10),(3,12),(4,8),(4,11),(4,12),(5,6),(5,8),(5,9),(6,7),(6,8),(6,10),(6,11),(7,10),(7,11),(7,12),(8,10),(8,11),(11,12)]

private def order13c : List (Fin 13) := [1,2,3,4,5,6,7,8,9,10,11,12]
private def label13c (i : Fin 13) : ℕ :=
  if i.val = 0 then 0 else 2^12 + 2^(i.val-1)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem packed13c : IsHalfConnected (listed edges13c.toFinset) := by
  apply Words.auto_sound (L := edges13c) (r := 0) (w := label13c) (l := order13c)
  · decide +kernel
  · have h : edges13c.all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Words.auto, Words.validate, Words.guess, Words.support_shift, Words.bulk_shift]
    decide +kernel

theorem exists13c : ∃ G : SimpleGraph (Fin 13), IsHalfConnected G :=
  ⟨_, packed13c⟩

#print axioms packed13c
#print axioms exists13c

end OMA.S_half_connected_spanning_subgraphs

