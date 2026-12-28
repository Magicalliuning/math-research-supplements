import JoinLink
import LocalPack

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case25a
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 13 × Fin 13) :=
  [(0,2),(0,9),(0,11),(0,12),(1,3),(1,4),(1,8),(1,11),(1,12),(2,3),(2,4),(2,5),(2,12),(3,4),(3,5),(3,7),(3,11),(4,5),(4,6),(4,12),(5,6),(6,8),(6,10),(6,11),(7,8),(7,9),(7,12),(8,9),(8,10),(8,11),(9,10),(9,12),(10,11),(10,12),(11,12)]

def HL : SimpleGraph (Fin 13) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 13) := HL

private def lL : List (Fin 13) := [1,2,3,4,5,6,7,8,9,10,11,12]
private def wL (i : Fin 13) : ℕ :=
  if i.val = 0 then 0 else 2^12 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 13) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 21948482176 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 35 := by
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
    connectingCount (HL ⊔ link 0 1) = 24360000128+21948482176 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (35+1) := by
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

private theorem statsL : Stats GL 0 1 35 24360000128 2411517952 :=
  (make_stats (B := 2411517952) (Y := 24360000128) (C := 21948482176) (m := 35) (by decide)
    omitL countL plusL (by decide +kernel)).1

def embedL : Fin 13 ↪ Fin 25 where
  toFun i := ⟨if i.val < 2 then 23+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 14 × Fin 14) :=
  [(0,4),(0,5),(0,9),(0,11),(0,13),(1,2),(1,5),(1,8),(1,13),(2,3),(2,4),(2,5),(2,7),(2,9),(3,4),(3,5),(3,12),(3,13),(4,5),(4,10),(4,11),(5,6),(5,9),(6,8),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(7,12),(8,12),(8,13),(9,11),(10,11),(10,13),(12,13)]

def HR : SimpleGraph (Fin 14) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 14) := HR

private def lR : List (Fin 14) := [1,2,3,4,5,6,7,8,9,10,11,12,13]
private def wR (i : Fin 14) : ℕ :=
  if i.val = 0 then 0 else 2^13 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 14) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 87983726296 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 37 := by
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
    connectingCount (HR ⊔ link 0 1) = 97911504256+87983726296 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (37+1) := by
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

private theorem statsR : Stats GR 0 1 37 97911504256 9927777960 :=
  (make_stats (B := 9927777960) (Y := 97911504256) (C := 87983726296) (m := 37) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 14 ↪ Fin 25 where
  toFun i := ⟨if i.val < 2 then 23+i.val else 11+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 25) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 72 ∧
    connectingCount graph = 2361183241434822606848 := by
  exact join_stats (C := 2361183241434822606848) (M := 72) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 25), IsHalfConnected G := ⟨graph,checked.1⟩

#print axioms checked
#print axioms witness

end OMA.S_half_connected_spanning_subgraphs.Case25a
