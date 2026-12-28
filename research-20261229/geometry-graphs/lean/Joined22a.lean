import JoinLink
import LocalPack

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case22a
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 12 × Fin 12) :=
  [(0,2),(0,3),(0,4),(0,6),(0,8),(0,9),(0,10),(0,11),(1,2),(1,3),(1,4),(1,10),(2,4),(2,5),(2,7),(3,4),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,10),(5,6),(5,7),(5,10),(5,11),(6,8),(7,9),(9,11),(10,11)]

def HL : SimpleGraph (Fin 12) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 12) := (HL ⊔ link 0 1)

private def lL : List (Fin 12) := [1,2,3,4,5,6,7,8,9,10,11]
private def wL (i : Fin 12) : ℕ :=
  if i.val = 0 then 0 else 2^11 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 12) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 1287234040 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 31 := by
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
    connectingCount (HL ⊔ link 0 1) = 1392937744+1287234040 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (31+1) := by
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

private theorem statsL : Stats GL 0 1 32 2785875488 105703704 :=
  (make_stats (B := 105703704) (Y := 1392937744) (C := 1287234040) (m := 31) (by decide)
    omitL countL plusL (by decide +kernel)).2

def embedL : Fin 12 ↪ Fin 22 where
  toFun i := ⟨if i.val < 2 then 20+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 12 × Fin 12) :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(0,8),(0,9),(1,2),(1,3),(1,8),(1,9),(2,3),(2,4),(2,11),(3,5),(3,7),(3,8),(4,5),(4,7),(4,9),(4,10),(5,6),(5,9),(5,10),(6,8),(6,11),(7,8),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(10,11)]

def HR : SimpleGraph (Fin 12) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 12) := HR

private def lR : List (Fin 12) := [1,2,3,4,5,6,7,8,9,10,11]
private def wR (i : Fin 12) : ℕ :=
  if i.val = 0 then 0 else 2^11 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 12) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 12266178928 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 34 := by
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
    connectingCount (HR ⊔ link 0 1) = 13281576880+12266178928 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (34+1) := by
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

private theorem statsR : Stats GR 0 1 34 13281576880 1015397952 :=
  (make_stats (B := 1015397952) (Y := 13281576880) (C := 12266178928) (m := 34) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 12 ↪ Fin 22 where
  toFun i := ⟨if i.val < 2 then 20+i.val else 10+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 22) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 66 ∧
    connectingCount graph = 36893488147419103232 := by
  exact join_stats (C := 36893488147419103232) (M := 66) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 22), IsHalfConnected G := ⟨graph,checked.1⟩

#print axioms checked
#print axioms witness

end OMA.S_half_connected_spanning_subgraphs.Case22a
