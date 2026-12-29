import Root

/-! A switch preserving the degrees of every vertex of the seven-vertex
example from Philip Weiss, MathOverflow 516850. Check both counts using
the upstream definitions and finite root-component certificates. -/
namespace OMA.S_half_connected_spanning_subgraphs.Prism
open SimpleGraph Finset RootDP

def base : Finset (Fin 5 × Fin 5) := {(0,1),(0,3),(0,4),(2,3),(2,4),(3,4)}
def left : Finset (Fin 7 × Fin 7) := {(0,1),(0,3),(0,4),(0,5),(1,5),(1,6),
  (2,3),(2,4),(2,5),(2,6),(3,4),(3,6),(4,5)}
def right : Finset (Fin 7 × Fin 7) := {(0,1),(0,3),(0,4),(0,6),(1,5),(1,6),
  (2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(4,5)}

def ix (S : Finset (Fin 7)) : ℕ :=
  (if 1 ∈ S then 1 else 0) + (if 2 ∈ S then 2 else 0) +
  (if 3 ∈ S then 4 else 0) + (if 4 ∈ S then 8 else 0) +
  (if 5 ∈ S then 16 else 0) + (if 6 ∈ S then 32 else 0)

def leftTable (S : Finset (Fin 7)) : ℕ :=
  [1,1,0,0,1,1,1,1,1,1,1,1,4,4,14,14,
    1,4,1,4,1,4,5,18,4,14,14,48,14,48,134,440,
    0,1,0,1,1,5,4,18,0,1,1,6,4,18,48,182,
    0,4,1,18,1,18,18,198,0,14,14,182,14,182,440,4096][ix S]?.getD 0

set_option maxHeartbeats 4800000 in
theorem left_count : connectingCount (listed left) = 4096 := by
  have h : check 0 (fun S => (edgeList left S).card) leftTable := by
    unfold check
    decide +kernel
  have h' := valid (edgeList_correct left) h univ (mem_univ 0)
  rw [count_full] at h'
  exact h'.symm.trans (by decide +kernel)

def rightTable (S : Finset (Fin 7)) : ℕ :=
  [1,1,0,0,1,1,1,1,1,1,1,1,4,4,14,14,
    0,1,0,1,1,5,4,18,1,5,4,18,14,52,124,438,
    1,4,1,4,1,4,5,18,1,4,5,18,4,16,52,180,
    0,4,1,18,1,18,18,198,1,18,18,198,14,180,438,4068][ix S]?.getD 0

set_option maxHeartbeats 4800000 in
theorem right_count : connectingCount (listed right) = 4068 := by
  have h : check 0 (fun S => (edgeList right S).card) rightTable := by
    unfold check
    decide +kernel
  have h' := valid (edgeList_correct right) h univ (mem_univ 0)
  rw [count_full] at h'
  exact h'.symm.trans (by decide +kernel)

theorem edge_totals : (listed left).edgeSet.ncard=13 ∧ (listed right).edgeSet.ncard=13 := by
  have h := edgeList_correct left univ
  have g := edgeList_correct right univ
  rw [inside_full] at h g
  rw [← h,← g]
  decide +kernel

theorem compare : IsHalfConnected (listed left) ∧ ¬IsHalfConnected (listed right) := by
  unfold IsHalfConnected
  rw [edge_totals.1,edge_totals.2,left_count,right_count]
  decide

#print axioms left_count
#print axioms right_count
#print axioms compare
end OMA.S_half_connected_spanning_subgraphs.Prism
