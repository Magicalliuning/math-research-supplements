import JoinLink
import LocalPack
import JoinTwist
import QuickDegree

/-! Extract of the 13--20 range in the read-only PortableRange.lean. -/
section FileJoined13

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case13
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 6 × Fin 6) :=
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def HL : SimpleGraph (Fin 6) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 6) := (HL ⊔ link 0 1)

private def lL : List (Fin 6) := [1,2,3,4,5]
private def wL (i : Fin 6) : ℕ :=
  if i.val = 0 then 0 else 2^5 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 6) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 5564 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 13 := by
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
    connectingCount (HL ⊔ link 0 1) = 6860+5564 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (13+1) := by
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

private theorem statsL : Stats GL 0 1 14 13720 1296 :=
  (make_stats (B := 1296) (Y := 6860) (C := 5564) (m := 13) (by decide)
    omitL countL plusL (by decide +kernel)).2

def embedL : Fin 6 ↪ Fin 13 where
  toFun i := ⟨if i.val < 2 then 11+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 9 × Fin 9) :=
  [(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,6),(3,7),(3,8),(4,5),(4,6),(5,7),(5,8)]

def HR : SimpleGraph (Fin 9) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 9) := HR

private def lR : List (Fin 9) := [1,2,3,4,5,6,7,8]
private def wR (i : Fin 9) : ℕ :=
  if i.val = 0 then 0 else 2^8 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 489698 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 20 := by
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
    connectingCount (HR ⊔ link 0 1) = 640316+489698 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (20+1) := by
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

private theorem statsR : Stats GR 0 1 20 640316 150618 :=
  (make_stats (B := 150618) (Y := 640316) (C := 489698) (m := 20) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 9 ↪ Fin 13 where
  toFun i := ⟨if i.val < 2 then 11+i.val else 4+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 13) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 34 ∧
    connectingCount graph = 8589934592 := by
  exact join_stats (C := 8589934592) (M := 34) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 13), IsHalfConnected G := ⟨graph,checked.1⟩


end OMA.S_half_connected_spanning_subgraphs.Case13

end FileJoined13

section FileJoined14

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case14
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 7 × Fin 7) :=
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6)]

def HL : SimpleGraph (Fin 7) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 7) := HL

private def lL : List (Fin 7) := [1,2,3,4,5,6]
private def wL (i : Fin 7) : ℕ :=
  if i.val = 0 then 0 else 2^6 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 7) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 40964 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 16 := by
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
    connectingCount (HL ⊔ link 0 1) = 50192+40964 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (16+1) := by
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

private theorem statsL : Stats GL 0 1 16 50192 9228 :=
  (make_stats (B := 9228) (Y := 50192) (C := 40964) (m := 16) (by decide)
    omitL countL plusL (by decide +kernel)).1

def embedL : Fin 7 ↪ Fin 14 where
  toFun i := ⟨if i.val < 2 then 12+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 9 × Fin 9) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,8),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(7,8)]

def HR : SimpleGraph (Fin 9) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 9) := HR

private def lR : List (Fin 9) := [1,2,3,4,5,6,7,8]
private def wR (i : Fin 9) : ℕ :=
  if i.val = 0 then 0 else 2^8 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 518464 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 20 := by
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
    connectingCount (HR ⊔ link 0 1) = 721984+518464 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (20+1) := by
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

private theorem statsR : Stats GR 0 1 20 721984 203520 :=
  (make_stats (B := 203520) (Y := 721984) (C := 518464) (m := 20) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 9 ↪ Fin 14 where
  toFun i := ⟨if i.val < 2 then 12+i.val else 5+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 14) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 36 ∧
    connectingCount graph = 34359738368 := by
  exact join_stats (C := 34359738368) (M := 36) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 14), IsHalfConnected G := ⟨graph,checked.1⟩


end OMA.S_half_connected_spanning_subgraphs.Case14

end FileJoined14

section FileJoined15

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case15
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 8 × Fin 8) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,5),(1,7),(2,3),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7)]

def HL : SimpleGraph (Fin 8) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 8) := HL

private def lL : List (Fin 8) := [1,2,3,4,5,6,7]
private def wL (i : Fin 8) : ℕ :=
  if i.val = 0 then 0 else 2^7 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 8) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 163280 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 18 := by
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
    connectingCount (HL ⊔ link 0 1) = 197536+163280 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (18+1) := by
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

private theorem statsL : Stats GL 0 1 18 197536 34256 :=
  (make_stats (B := 34256) (Y := 197536) (C := 163280) (m := 18) (by decide)
    omitL countL plusL (by decide +kernel)).1

def embedL : Fin 8 ↪ Fin 15 where
  toFun i := ⟨if i.val < 2 then 13+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 9 × Fin 9) :=
  [(0,2),(0,5),(0,7),(0,8),(1,2),(1,4),(1,5),(1,8),(2,3),(2,4),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(4,5),(4,7),(5,7),(5,8),(6,8)]

def HR : SimpleGraph (Fin 9) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 9) := HR

private def lR : List (Fin 9) := [1,2,3,4,5,6,7,8]
private def wR (i : Fin 9) : ℕ :=
  if i.val = 0 then 0 else 2^8 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 1235914 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 21 := by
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
    connectingCount (HR ⊔ link 0 1) = 1424182+1235914 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (21+1) := by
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

private theorem statsR : Stats GR 0 1 21 1424182 188268 :=
  (make_stats (B := 188268) (Y := 1424182) (C := 1235914) (m := 21) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 9 ↪ Fin 15 where
  toFun i := ⟨if i.val < 2 then 13+i.val else 6+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 15) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 39 ∧
    connectingCount graph = 274877906944 := by
  exact join_stats (C := 274877906944) (M := 39) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 15), IsHalfConnected G := ⟨graph,checked.1⟩


end OMA.S_half_connected_spanning_subgraphs.Case15

end FileJoined15

section FileJoined16

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case16
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 9 × Fin 9) :=
  [(0,2),(0,6),(0,8),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,8),(4,6),(4,7),(5,6),(5,8),(7,8)]

def HL : SimpleGraph (Fin 9) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 9) := (HL ⊔ link 0 1)

private def lL : List (Fin 9) := [1,2,3,4,5,6,7,8]
private def wL (i : Fin 9) : ℕ :=
  if i.val = 0 then 0 else 2^8 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 1284896 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 21 := by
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
    connectingCount (HL ⊔ link 0 1) = 1552238+1284896 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (21+1) := by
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

private theorem statsL : Stats GL 0 1 22 3104476 267342 :=
  (make_stats (B := 267342) (Y := 1552238) (C := 1284896) (m := 21) (by decide)
    omitL countL plusL (by decide +kernel)).2

def embedL : Fin 9 ↪ Fin 16 where
  toFun i := ⟨if i.val < 2 then 14+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 9 × Fin 9) :=
  [(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,8),(3,4),(3,5),(3,7),(4,6),(4,7),(5,8),(6,7)]

def HR : SimpleGraph (Fin 9) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 9) := HR

private def lR : List (Fin 9) := [1,2,3,4,5,6,7,8]
private def wR (i : Fin 9) : ℕ :=
  if i.val = 0 then 0 else 2^8 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 612272 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 20 := by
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
    connectingCount (HR ⊔ link 0 1) = 717392+612272 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (20+1) := by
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

private theorem statsR : Stats GR 0 1 20 717392 105120 :=
  (make_stats (B := 105120) (Y := 717392) (C := 612272) (m := 20) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 9 ↪ Fin 16 where
  toFun i := ⟨if i.val < 2 then 14+i.val else 7+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 16) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 42 ∧
    connectingCount graph = 2199023255552 := by
  exact join_stats (C := 2199023255552) (M := 42) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 16), IsHalfConnected G := ⟨graph,checked.1⟩


end OMA.S_half_connected_spanning_subgraphs.Case16

end FileJoined16

section FileJoined17

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case17
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 9 × Fin 9) :=
  [(0,5),(0,8),(1,2),(1,4),(1,6),(2,3),(2,4),(2,5),(2,6),(2,8),(3,4),(3,5),(3,7),(3,8),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7)]

def HL : SimpleGraph (Fin 9) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 9) := (HL ⊔ link 0 1)

private def lL : List (Fin 9) := [1,2,3,4,5,6,7,8]
private def wL (i : Fin 9) : ℕ :=
  if i.val = 0 then 0 else 2^8 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 495146 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 20 := by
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
    connectingCount (HL ⊔ link 0 1) = 763518+495146 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (20+1) := by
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

private theorem statsL : Stats GL 0 1 21 1527036 268372 :=
  (make_stats (B := 268372) (Y := 763518) (C := 495146) (m := 20) (by decide)
    omitL countL plusL (by decide +kernel)).2

def embedL : Fin 9 ↪ Fin 17 where
  toFun i := ⟨if i.val < 2 then 15+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 10 × Fin 10) :=
  [(0,5),(0,6),(0,8),(1,2),(1,5),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,9),(5,6),(7,8),(8,9)]

def HR : SimpleGraph (Fin 10) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 10) := HR

private def lR : List (Fin 10) := [1,2,3,4,5,6,7,8,9]
private def wR (i : Fin 10) : ℕ :=
  if i.val = 0 then 0 else 2^9 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 10) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 18454768 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 25 := by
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
    connectingCount (HR ⊔ link 0 1) = 24018824+18454768 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (25+1) := by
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

private theorem statsR : Stats GR 0 1 25 24018824 5564056 :=
  (make_stats (B := 5564056) (Y := 24018824) (C := 18454768) (m := 25) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 10 ↪ Fin 17 where
  toFun i := ⟨if i.val < 2 then 15+i.val else 7+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 17) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 46 ∧
    connectingCount graph = 35184372088832 := by
  exact join_stats (C := 35184372088832) (M := 46) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 17), IsHalfConnected G := ⟨graph,checked.1⟩


end OMA.S_half_connected_spanning_subgraphs.Case17

end FileJoined17

section FileJoined18

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case18
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 10 × Fin 10) :=
  [(0,2),(0,3),(0,4),(0,5),(0,9),(1,3),(1,5),(1,7),(2,3),(2,7),(2,8),(3,6),(3,7),(4,8),(4,9),(5,6),(5,8),(5,9),(6,7),(6,8),(6,9),(8,9)]

def HL : SimpleGraph (Fin 10) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 10) := HL

private def lL : List (Fin 10) := [1,2,3,4,5,6,7,8,9]
private def wL (i : Fin 10) : ℕ :=
  if i.val = 0 then 0 else 2^9 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 10) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 2122016 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 22 := by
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
    connectingCount (HL ⊔ link 0 1) = 2604128+2122016 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (22+1) := by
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

private theorem statsL : Stats GL 0 1 22 2604128 482112 :=
  (make_stats (B := 482112) (Y := 2604128) (C := 2122016) (m := 22) (by decide)
    omitL countL plusL (by decide +kernel)).1

def embedL : Fin 10 ↪ Fin 18 where
  toFun i := ⟨if i.val < 2 then 16+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 10 × Fin 10) :=
  [(0,2),(0,5),(0,7),(0,8),(0,9),(1,2),(1,3),(1,8),(1,9),(2,4),(2,5),(2,6),(2,9),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(5,6),(5,9),(6,7),(6,9),(7,8),(8,9)]

def HR : SimpleGraph (Fin 10) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 10) := HR

private def lR : List (Fin 10) := [1,2,3,4,5,6,7,8,9]
private def wR (i : Fin 10) : ℕ :=
  if i.val = 0 then 0 else 2^9 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 10) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 99189976 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 27 := by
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
    connectingCount (HR ⊔ link 0 1) = 110109584+99189976 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (27+1) := by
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

private theorem statsR : Stats GR 0 1 27 110109584 10919608 :=
  (make_stats (B := 10919608) (Y := 110109584) (C := 99189976) (m := 27) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 10 ↪ Fin 18 where
  toFun i := ⟨if i.val < 2 then 16+i.val else 8+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 18) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 49 ∧
    connectingCount graph = 281474976710656 := by
  exact join_stats (C := 281474976710656) (M := 49) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 18), IsHalfConnected G := ⟨graph,checked.1⟩


end OMA.S_half_connected_spanning_subgraphs.Case18

end FileJoined18

section FileJoined19

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case19
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 10 × Fin 10) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(2,3),(2,7),(2,8),(2,9),(3,5),(3,8),(4,6),(4,7),(4,8),(4,9),(5,6),(5,8),(6,8),(6,9),(7,9),(8,9)]

def HL : SimpleGraph (Fin 10) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 10) := (HL ⊔ link 0 1)

private def lL : List (Fin 10) := [1,2,3,4,5,6,7,8,9]
private def wL (i : Fin 10) : ℕ :=
  if i.val = 0 then 0 else 2^9 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 10) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 9927294 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 24 := by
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
    connectingCount (HL ⊔ link 0 1) = 11872274+9927294 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (24+1) := by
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

private theorem statsL : Stats GL 0 1 25 23744548 1944980 :=
  (make_stats (B := 1944980) (Y := 11872274) (C := 9927294) (m := 24) (by decide)
    omitL countL plusL (by decide +kernel)).2

def embedL : Fin 10 ↪ Fin 19 where
  toFun i := ⟨if i.val < 2 then 17+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 11 × Fin 11) :=
  [(0,2),(0,7),(0,8),(0,9),(0,10),(1,3),(1,5),(1,6),(1,7),(1,8),(2,3),(2,5),(2,6),(3,4),(3,6),(3,9),(3,10),(4,5),(4,6),(4,8),(5,7),(5,9),(5,10),(6,8),(6,9),(7,8),(7,9),(8,10)]

def HR : SimpleGraph (Fin 11) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 11) := HR

private def lR : List (Fin 11) := [1,2,3,4,5,6,7,8,9,10]
private def wR (i : Fin 11) : ℕ :=
  if i.val = 0 then 0 else 2^10 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 11) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 176714504 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 28 := by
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
    connectingCount (HR ⊔ link 0 1) = 190824582+176714504 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (28+1) := by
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

private theorem statsR : Stats GR 0 1 28 190824582 14110078 :=
  (make_stats (B := 14110078) (Y := 190824582) (C := 176714504) (m := 28) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 11 ↪ Fin 19 where
  toFun i := ⟨if i.val < 2 then 17+i.val else 8+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 19) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 53 ∧
    connectingCount graph = 4503599627370496 := by
  exact join_stats (C := 4503599627370496) (M := 53) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 19), IsHalfConnected G := ⟨graph,checked.1⟩


end OMA.S_half_connected_spanning_subgraphs.Case19

end FileJoined19

section FileJoined20

/-! Both local counts are computed from the edge lists by the kernel.
The terminal embeddings place the shared vertices at the last two labels. -/

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case20
open RootDP Join

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def edgesL : List (Fin 11 × Fin 11) :=
  [(0,3),(0,8),(0,9),(0,10),(1,3),(1,5),(1,7),(1,10),(2,4),(2,6),(2,9),(2,10),(3,4),(3,6),(3,7),(4,5),(4,8),(4,10),(5,7),(5,8),(5,9),(5,10),(6,7),(6,9),(7,8),(9,10)]

def HL : SimpleGraph (Fin 11) := listed edgesL.toFinset
def GL : SimpleGraph (Fin 11) := HL

private def lL : List (Fin 11) := [1,2,3,4,5,6,7,8,9,10]
private def wL (i : Fin 11) : ℕ :=
  if i.val = 0 then 0 else 2^10 + 2^(i.val-1)

private theorem omitL : ¬HL.Adj 0 1 := by
  change ¬((0 : Fin 11) ≠ 1 ∧ ((0,1) ∈ edgesL.toFinset ∨ (1,0) ∈ edgesL.toFinset))
  decide +kernel

private theorem countL :
    connectingCount HL = 38947888 ∧ 2 ^ HL.edgeSet.ncard = 2 ^ 26 := by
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
    connectingCount (HL ⊔ link 0 1) = 45088144+38947888 ∧
      2 ^ (HL ⊔ link 0 1).edgeSet.ncard = 2 ^ (26+1) := by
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

private theorem statsL : Stats GL 0 1 26 45088144 6140256 :=
  (make_stats (B := 6140256) (Y := 45088144) (C := 38947888) (m := 26) (by decide)
    omitL countL plusL (by decide +kernel)).1

def embedL : Fin 11 ↪ Fin 20 where
  toFun i := ⟨if i.val < 2 then 18+i.val else 0+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel


def edgesR : List (Fin 11 × Fin 11) :=
  [(0,2),(0,3),(0,4),(0,5),(0,7),(0,9),(0,10),(1,4),(1,8),(1,10),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,8),(4,5),(4,7),(4,10),(5,6),(5,8),(5,10),(6,7),(6,8),(6,9),(6,10),(7,9),(8,9)]

def HR : SimpleGraph (Fin 11) := listed edgesR.toFinset
def GR : SimpleGraph (Fin 11) := HR

private def lR : List (Fin 11) := [1,2,3,4,5,6,7,8,9,10]
private def wR (i : Fin 11) : ℕ :=
  if i.val = 0 then 0 else 2^10 + 2^(i.val-1)

private theorem omitR : ¬HR.Adj 0 1 := by
  change ¬((0 : Fin 11) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
  decide +kernel

private theorem countR :
    connectingCount HR = 348812252 ∧ 2 ^ HR.edgeSet.ncard = 2 ^ 29 := by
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
    connectingCount (HR ⊔ link 0 1) = 407534344+348812252 ∧
      2 ^ (HR ⊔ link 0 1).edgeSet.ncard = 2 ^ (29+1) := by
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

private theorem statsR : Stats GR 0 1 29 407534344 58722092 :=
  (make_stats (B := 58722092) (Y := 407534344) (C := 348812252) (m := 29) (by decide)
    omitR countR plusR (by decide +kernel)).1

def embedR : Fin 11 ↪ Fin 20 where
  toFun i := ⟨if i.val < 2 then 18+i.val else 9+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

private theorem frame : Frame embedL embedR 0 1 0 1 := by
  constructor <;> decide +kernel

def graph : SimpleGraph (Fin 20) := GL.map embedL ⊔ GR.map embedR

theorem checked : IsHalfConnected graph ∧ graph.edgeSet.ncard = 55 ∧
    connectingCount graph = 18014398509481984 := by
  exact join_stats (C := 18014398509481984) (M := 55) frame omitR statsL statsR
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem witness : ∃ G : SimpleGraph (Fin 20), IsHalfConnected G := ⟨graph,checked.1⟩


end OMA.S_half_connected_spanning_subgraphs.Case20

end FileJoined20
section FileTwist13

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case13
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 9 ↪ Fin 13 where
  toFun i := ⟨if i.val < 2 then 12-i.val else 4+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 13) := GL.map embedL ⊔ GR.map reversedR

theorem same_size : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 11 5
  unfold graph alternative GL HL GR HR
  simp only [← list_link, lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 13),
    IsHalfConnected A ∧ IsHalfConnected B ∧ A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,same_size,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case13

end FileTwist13

section FileTwist14

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case14
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 9 ↪ Fin 14 where
  toFun i := ⟨if i.val < 2 then 13-i.val else 5+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 14) := GL.map embedL ⊔ GR.map reversedR

theorem same_size : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 12 1
  unfold graph alternative GL HL GR HR
  simp only [lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 14),
    IsHalfConnected A ∧ IsHalfConnected B ∧ A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,same_size,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case14

end FileTwist14

section FileTwist15

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case15
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 9 ↪ Fin 15 where
  toFun i := ⟨if i.val < 2 then 14-i.val else 6+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 15) := GL.map embedL ⊔ GR.map reversedR

theorem same_size : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 13 4
  unfold graph alternative GL HL GR HR
  simp only [lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 15),
    IsHalfConnected A ∧ IsHalfConnected B ∧ A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,same_size,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case15

end FileTwist15

section FileTwist16

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case16
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 9 ↪ Fin 16 where
  toFun i := ⟨if i.val < 2 then 15-i.val else 7+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 16) := GL.map embedL ⊔ GR.map reversedR

theorem same_size : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 9) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 14 4
  unfold graph alternative GL HL GR HR
  simp only [← list_link, lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 16),
    IsHalfConnected A ∧ IsHalfConnected B ∧ A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,same_size,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case16

end FileTwist16

section FileTwist17

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case17
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 10 ↪ Fin 17 where
  toFun i := ⟨if i.val < 2 then 16-i.val else 7+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 17) := GL.map embedL ⊔ GR.map reversedR

theorem same_size : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 10) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 10) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 16 5
  unfold graph alternative GL HL GR HR
  simp only [← list_link, lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 17),
    IsHalfConnected A ∧ IsHalfConnected B ∧ A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,same_size,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case17

end FileTwist17

section FileTwist18

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case18
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 10 ↪ Fin 18 where
  toFun i := ⟨if i.val < 2 then 17-i.val else 8+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 18) := GL.map embedL ⊔ GR.map reversedR

theorem same_size : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 10) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 10) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 16 1
  unfold graph alternative GL HL GR HR
  simp only [lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 18),
    IsHalfConnected A ∧ IsHalfConnected B ∧ A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,same_size,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case18

end FileTwist18

section FileTwist19

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case19
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 11 ↪ Fin 19 where
  toFun i := ⟨if i.val < 2 then 18-i.val else 8+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 19) := GL.map embedL ⊔ GR.map reversedR

theorem same_size : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 11) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 11) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 17 4
  unfold graph alternative GL HL GR HR
  simp only [← list_link, lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 19),
    IsHalfConnected A ∧ IsHalfConnected B ∧ A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,same_size,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case19

end FileTwist19

section FileTwist20

open SimpleGraph
namespace OMA.S_half_connected_spanning_subgraphs.Case20
open RootDP Join

set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def reversedR : Fin 11 ↪ Fin 20 where
  toFun i := ⟨if i.val < 2 then 19-i.val else 9+(i.val-2), by split <;> omega⟩
  inj' := by unfold Function.Injective; decide +kernel

def alternative : SimpleGraph (Fin 20) := GL.map embedL ⊔ GR.map reversedR

theorem same_size : graph.edgeSet.ncard = alternative.edgeSet.ncard := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 11) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  have hp : 2 ^ graph.edgeSet.ncard = 2 ^ alternative.edgeSet.ncard :=
    (twist_counts (H := GL) h₁ h₂ h₃).2
  rcases lt_trichotomy graph.edgeSet.ncard alternative.edgeSet.ncard with h|h|h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp).elim
  · exact h
  · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) h).ne hp.symm).elim

theorem alternative_half : IsHalfConnected alternative := by
  have h₁ : Frame embedL embedR 0 1 0 1 := by constructor <;> decide +kernel
  have h₂ : Frame embedL reversedR 0 1 1 0 := by constructor <;> decide +kernel
  have h₃ : ¬GR.Adj 0 1 := by
    change ¬((0 : Fin 11) ≠ 1 ∧ ((0,1) ∈ edgesR.toFinset ∨ (1,0) ∈ edgesR.toFinset))
    decide +kernel
  exact (twist_half (H := GL) h₁ h₂ h₃).mp checked.1

theorem separate : IsEmpty (graph ≃g alternative) := by
  apply distinguish 18 4
  unfold graph alternative GL HL GR HR
  simp only [lifted, listed_union, lift_to_list, merge_lists, incident_fast, degree_fast]
  decide +kernel

theorem pair : ∃ A B : SimpleGraph (Fin 20),
    IsHalfConnected A ∧ IsHalfConnected B ∧ A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) :=
  ⟨_,_,checked.1,alternative_half,same_size,separate⟩

#print axioms pair

end OMA.S_half_connected_spanning_subgraphs.Case20

end FileTwist20

namespace OMA.S_half_connected_spanning_subgraphs
open SimpleGraph
theorem equal_size_pairs {n : ℕ} (hl : 13 ≤ n) (hu : n ≤ 20) :
    ∃ A B : SimpleGraph (Fin n), IsHalfConnected A ∧ IsHalfConnected B ∧
      A.edgeSet.ncard = B.edgeSet.ncard ∧ IsEmpty (A ≃g B) := by
  rcases show n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 by
    omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Case13.pair
  · exact Case14.pair
  · exact Case15.pair
  · exact Case16.pair
  · exact Case17.pair
  · exact Case18.pair
  · exact Case19.pair
  · exact Case20.pair
#print axioms equal_size_pairs
#print axioms Case13.checked
#print axioms Case14.checked
#print axioms Case15.checked
#print axioms Case16.checked
#print axioms Case17.checked
#print axioms Case18.checked
#print axioms Case19.checked
#print axioms Case20.checked
end OMA.S_half_connected_spanning_subgraphs
