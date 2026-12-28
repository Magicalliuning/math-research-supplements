import JoinLink
import LocalPack

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case24a
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 13 × Fin 13) :=
  [(0,3),(0,4),(0,5),(0,12),(1,3),(1,4),(1,5),(1,8),(1,10),(2,6),(2,7),(2,9),(2,10),(3,6),(3,7),(3,11),(3,12),(4,6),(4,8),(4,12),(5,7),(5,11),(5,12),(6,8),(6,9),(6,10),(7,8),(7,10),(7,12),(8,9),(8,11),(8,12),(9,11)]

def HL : SimpleGraph (Fin 13) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 13) := HL

private def lL : List (Fin 13) := [1,2,3,4,5,6,7,8,9,10,11,12]
private def wL (i : Fin 13) : ℕ :=
  if i.val = 0 then 0 else 2^12 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 13) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 4988403392 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 33 := by
  apply Words.check_counts (L := edgesL) (r := 0) (l := lL) (w := wL)
  · decide +kernel
  · have h : (edgesL).all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Words.twoCounts, Words.pairTest, Words.guess, Words.support_shift, Words.bulk_shift]
    decide +kernel

private theorem plusL :
    connectingCount (HL ⊔ link 0 1) = 5559066160+4988403392 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (33+1) := by
  unfold HL
  rw [← list_link]
  apply Words.check_counts (L := ((0,1)::edgesL)) (r := 0) (l := lL) (w := wL)
  · decide +kernel
  · have h : (((0,1)::edgesL)).all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Words.twoCounts, Words.pairTest, Words.guess, Words.support_shift, Words.bulk_shift]
    decide +kernel

private theorem statsL : Stats GL 0 1 33 5559066160 570662768 :=
  (make_stats (B := 570662768) (Y := 5559066160) (C := 4988403392) (m := 33) (by decide)
    omitL countL plusL (by decide +kernel)).1

def embedL : Fin 13 ↪ Fin 24 where
  toFun i := ⟨if i.val < 2 then 22+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 13 × Fin 13) :=
  [(0,2),(0,3),(0,5),(0,7),(0,8),(0,9),(0,11),(0,12),(1,2),(1,6),(1,9),(1,10),(2,3),(2,6),(2,8),(2,9),(3,4),(3,7),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,11),(5,11),(5,12),(6,8),(6,9),(6,11),(6,12),(7,10),(7,11),(7,12),(8,10),(8,12),(9,11),(10,11)]

def HR : SimpleGraph (Fin 13) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 13) := HR

private def lR : List (Fin 13) := [1,2,3,4,5,6,7,8,9,10,11,12]
private def wR (i : Fin 13) : ℕ :=
  if i.val = 0 then 0 else 2^12 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 13) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 198333537280 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 38 := by
  apply Words.check_counts (L := edgesR) (r := 0) (l := lR) (w := wR)
  · decide +kernel
  · have h : (edgesR).all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Words.twoCounts, Words.pairTest, Words.guess, Words.support_shift, Words.bulk_shift]
    decide +kernel

private theorem plusR :
    connectingCount (HR ⊔ link 0 1) = 213978295552+198333537280 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (38+1) := by
  unfold HR
  rw [← list_link]
  apply Words.check_counts (L := ((0,1)::edgesR)) (r := 0) (l := lR) (w := wR)
  · decide +kernel
  · have h : (((0,1)::edgesR)).all (fun p => decide (p.1 < p.2)) = true := by decide +kernel
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Words.twoCounts, Words.pairTest, Words.guess, Words.support_shift, Words.bulk_shift]
    decide +kernel

private theorem statsR : Stats GR 0 1 38 213978295552 15644758272 :=
  (make_stats (B := 15644758272) (Y := 213978295552) (C := 198333537280) (m := 38) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 13 ↪ Fin 24 where
  toFun i := ⟨if i.val < 2 then 22+i.val else 11+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 24) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 71 ∧
    connectingCount graph = 1180591620717411303424 := by
  exact join_stats (C := 1180591620717411303424) (M := 71) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 24), IsHalfConnected G := ⟨graph,checked.1⟩

#print axioms checked
#print axioms witness

end OMA.S_half_connected_spanning_subgraphs.Case24a
