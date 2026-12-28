import JoinLink
import LocalPack

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case21a
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 11 × Fin 11) :=
  [(0,2),(0,4),(0,8),(0,9),(1,2),(1,3),(1,5),(1,6),(1,9),(2,5),(2,8),(2,9),(3,4),(3,6),(3,7),(3,8),(3,10),(4,6),(4,7),(4,8),(4,9),(5,7),(5,9),(6,7),(6,8),(6,9),(7,8),(7,10),(9,10)]

def HL : SimpleGraph (Fin 11) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 11) := (HL ⊔ link 0 1)

private def lL : List (Fin 11) := [1,2,3,4,5,6,7,8,9,10]
private def wL (i : Fin 11) : ℕ :=
  if i.val = 0 then 0 else 2^10 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 11) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 343789552 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 29 := by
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
    connectingCount (HL ⊔ link 0 1) = 382767152+343789552 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (29+1) := by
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

private theorem statsL : Stats GL 0 1 30 765534304 38977600 :=
  (make_stats (B := 38977600) (Y := 382767152) (C := 343789552) (m := 29) (by decide)
    omitL countL plusL (by decide +kernel)).2

def embedL : Fin 11 ↪ Fin 21 where
  toFun i := ⟨if i.val < 2 then 19+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 12 × Fin 12) :=
  [(0,3),(0,4),(0,5),(0,7),(0,8),(0,11),(1,2),(1,5),(1,7),(2,4),(2,5),(2,6),(2,8),(2,9),(2,11),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,5),(4,6),(4,8),(4,11),(5,7),(6,8),(6,10),(7,10),(7,11),(9,10),(10,11)]

def HR : SimpleGraph (Fin 12) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 12) := HR

private def lR : List (Fin 12) := [1,2,3,4,5,6,7,8,9,10,11]
private def wR (i : Fin 12) : ℕ :=
  if i.val = 0 then 0 else 2^11 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 12) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 2585620328 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 32 := by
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
    connectingCount (HR ⊔ link 0 1) = 3034947888+2585620328 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (32+1) := by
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

private theorem statsR : Stats GR 0 1 32 3034947888 449327560 :=
  (make_stats (B := 449327560) (Y := 3034947888) (C := 2585620328) (m := 32) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 12 ↪ Fin 21 where
  toFun i := ⟨if i.val < 2 then 19+i.val else 9+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 21) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 62 ∧
    connectingCount graph = 2305843009213693952 := by
  exact join_stats (C := 2305843009213693952) (M := 62) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 21), IsHalfConnected G := ⟨graph,checked.1⟩

#print axioms checked
#print axioms witness

end OMA.S_half_connected_spanning_subgraphs.Case21a
