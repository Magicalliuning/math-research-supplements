import Root

/-! The seven-edge graph in yuka30240's Left to Solve note 3296440.
The two small root tables are witnesses checked by kernel reduction. -/
open SimpleGraph Finset
namespace OMA.S_half_connected_spanning_subgraphs.Join
open RootDP

def seed : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,3),(1,4),(2,4),(3,4)}
def seedPlus : Finset (Fin 5 × Fin 5) := insert (0,1) seed
def anchor := listed seedPlus

private def ix (S : Finset (Fin 5)) : ℕ :=
  (if 1 ∈ S then 1 else 0) + (if 2 ∈ S then 2 else 0) +
  (if 3 ∈ S then 4 else 0) + (if 4 ∈ S then 8 else 0)
private def tableA (S : Finset (Fin 5)) : ℕ :=
  [1,0,1,0,1,1,1,1,0,0,1,1,1,4,5,18][ix S]?.getD 0
private def tableB (S : Finset (Fin 5)) : ℕ :=
  [1,1,1,1,1,4,1,4,0,1,1,5,1,14,5,52][ix S]?.getD 0

set_option maxHeartbeats 1800000 in
private theorem initial : connectingCount (listed seed) = 18 := by
  have h : check 0 (fun S => (edgeList seed S).card) tableA := by
    unfold check
    decide +kernel
  have h' := valid (edgeList_correct seed) h univ (mem_univ 0)
  rw [count_full] at h'
  exact h'.symm.trans (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem finalCount : connectingCount anchor = 52 := by
  have h : check 0 (fun S => (edgeList seedPlus S).card) tableB := by
    unfold check
    decide +kernel
  have h' := valid (edgeList_correct seedPlus) h univ (mem_univ 0)
  rw [count_full] at h'
  exact h'.symm.trans (by decide +kernel)

theorem anchor_counts :
    2 ^ anchor.edgeSet.ncard = 128 ∧ (wired anchor 0 1).ncard = 68 ∧
      (splitSet anchor 0 1).ncard = 16 := by
  have h := edgeList_correct seedPlus univ
  rw [inside_full] at h
  have ht : anchor = listed seed ⊔ link 0 1 := by
    ext i j
    simp only [anchor, listed, seedPlus, link, fromRel_adj, sup_adj, mem_insert, Prod.mk.injEq]
    tauto
  have hn : ¬ (listed seed).Adj 0 1 := by
    simp only [listed,fromRel_adj]
    decide +kernel
  have hc := finalCount
  have hw := split_plus_connected anchor 0 1
  have hu := split_plus_connected (listed seed) 0 1
  have hc' := more_links (a := 0) (b := 1) (by decide) hn
  have ha := initial
  rw [← ht] at hc'
  have hb : splitSet anchor 0 1 = splitSet (listed seed) 0 1 := by
    rw [ht,split_links]
  rw [hb] at hw
  refine ⟨?_, by omega, ?_⟩
  · unfold anchor
    rw [← h]
    decide +kernel
  rw [hb]
  omega

#print axioms anchor_counts
end OMA.S_half_connected_spanning_subgraphs.Join
