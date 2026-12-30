import CutBridge
import CubeEntropy

/-! All bipartitions at once. The root s only chooses one of the two
sides as its label. The unused empty and full labels have zero mass. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {s t i j : Fin n} {H : Graph n}

def two (s : Fin n) (H : Graph n) : Prop :=
  ¬H.Connected ∧ ∃ v, touches H s v
def bond (s : Fin n) (S : Set (Fin n)) (H : Graph n) : Prop :=
  two s H ∧ side s H = S
def doubles (G : Graph n) (s : Fin n) (S : Set (Fin n)) :=
  {H | H ≤ G ∧ bond s S H}
def extra (G : Graph n) (s t : Fin n) :=
  {H | H ≤ G ∧ two s H ∧ H.Reachable s t}

lemma move_touch (ht : touches H s t)
    (hc : ¬(H.Reachable s i ↔ H.Reachable s j)) : touches H i j := by
  by_cases hi : H.Reachable s i
  · have hj : ¬H.Reachable s j := fun h => hc (iff_of_true hi h)
    have hj' := (ht j).resolve_left hj
    exact fun v => (ht v).imp hi.symm.trans hj'.symm.trans
  have hj : H.Reachable s j := by by_contra h; exact hc (iff_of_false hi h)
  have hi' := (ht i).resolve_left hi
  exact fun v => (ht v).symm.imp hi'.symm.trans hj.symm.trans

lemma cut_rules (s : Fin n) :
    Rules (fun x : Edges n => (g x).Connected) allcross
      (fun S x => bond s S (g x)) := by
  constructor
  · intro x y hxy hc
    exact hc.mono (fromEdgeSet_mono (coe_subset.mpr hxy))
  · intro S T x hS hT
    exact hS.2.symm.trans hT.2
  · intro S e x
    refine Sym2.inductionOn e ?_
    rintro i j he ⟨⟨hn,t,ht⟩,rfl⟩
    exact ⟨hn,reach_when_insert he (move_touch ht (cross_iff.mp he).2)⟩
  · intro S e y
    refine Sym2.inductionOn e ?_
    exact fun _ _ => some_cross
  · intro S e y
    refine Sym2.inductionOn e ?_
    exact fun _ _ => bridge_completion

lemma count_graph (G : Graph n) (P : Graph n → Prop) :
    cnt G.edgeSet.toFinset ∅ (fun x => P (g x)) =
      ({H : Graph n | H ≤ G ∧ P H}.ncard : ℝ) := by
  have h := mass_graph G P
  rw [CubeFlower.mass_count] at h
  simp only [cnt,cells,Finset.empty_union]
  exact_mod_cast h

lemma cut_card (G : Graph n) (S : Set (Fin n)) :
    (G.edgeSet.toFinset ∩ allcross S).card = (crossing G S).edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  apply congrArg Finset.card
  ext e
  refine Sym2.inductionOn e ?_
  intro a b
  rw [mem_inter,Set.mem_toFinset,cross_iff,Set.mem_toFinset,mem_edgeSet,mem_edgeSet]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.ne,h.2⟩⟩

theorem graph_entropy (G : Graph n) (s : Fin n) :
    ∑ S, theta (crossing G S).edgeSet.ncard * ((doubles G s S).ncard:ℝ) ≤
      potential G.edgeSet.ncard (connectingCount G) := by
  have hf := entropy (cut_rules s) G.edgeSet.toFinset ∅ (by simp)
  simp_rw [cut_card G, count_graph G (bond s _)] at hf
  rw [count_graph G (fun H => H.Connected), ← Set.ncard_eq_toFinset_card'] at hf
  exact hf

#print axioms graph_entropy
end OMA.S_half_connected_spanning_subgraphs.CutFlower
