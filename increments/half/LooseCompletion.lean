import CrossingRank
import GeneralStructure
import Mathlib.Combinatorics.SimpleGraph.Star

/-! A strict loss in the rank-only completion test, for every proper edge
subset of a half-connected graph of order at least four. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates Finset Structure
open scoped Classical
variable {n : ℕ} {G F A H T : SimpleGraph (Fin n)} {x y z : Fin n}

lemma orient_missing (hn : 4≤n) (hg : IsHalfConnected G) (hlt : H < G) :
    ∃ x y, G.Adj x y ∧ ¬ H.Adj x y ∧ 3 ≤ G.degree x := by
  have hex : ∃ i j, G.Adj i j ∧ ¬H.Adj i j := by
    by_contra! h
    exact hlt.not_ge (fun i j e => h i j e)
  obtain ⟨i,j,e,he⟩ := hex
  by_cases h : 3 ≤ G.degree i
  · exact ⟨i,j,e,he,h⟩
  have hi := half_min_deg_ge_two (by omega) hg i
  have hj := half_min_deg_ge_two (by omega) hg j
  refine ⟨j,i,e.symm,fun f => he f.symm,?_⟩
  by_contra! h'
  exact half_no_adj_deg2 hn hg e (by omega) (by omega)

lemma branch_tree (hc : G.Connected) (hd : 2 ≤ G.degree x) :
    ∃ T ≤ G, T.IsTree ∧ 2 ≤ T.degree x := by
  let S := G ⊓ starGraph x
  have ha : S.IsAcyclic := IsAcyclic.anti inf_le_right (isAcyclic_starGraph _)
  obtain ⟨T,hs,ht,hc'⟩ := hc.exists_isTree_le_of_le_of_isAcyclic inf_le_left ha
  have he : S.neighborFinset x = G.neighborFinset x := by
    ext i
    rw [mem_neighborFinset,mem_neighborFinset]
    exact ⟨fun e => e.1,fun e => ⟨e,starGraph_center_adj e.ne⟩⟩
  have hdeg : S.degree x = G.degree x := by
    rw [← card_neighborFinset_eq_degree,he,card_neighborFinset_eq_degree]
  exact ⟨T,ht,hc',hd.trans (hdeg ▸ (degree_le_of_le (v:=x) hs) : G.degree x ≤ T.degree x)⟩

lemma leaf_away (hn : 4≤n) (ht : T.IsTree) (hx : 2 ≤ T.degree x) (y : Fin n) :
    ∃ z, z≠x ∧ z≠y ∧ T.degree z=1 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨a,b,hab,ha,hb⟩ := ht.exists_ne_and_degree_eq_one
  by_cases he : a=y
  · exact ⟨b,by rintro rfl;omega,he ▸ hab.symm,hb⟩
  exact ⟨a,by rintro rfl;omega,he,ha⟩

lemma avoid_tree (hn : 4≤n) (hg : IsHalfConnected G) (e : G.Adj x y)
    (hd : 3 ≤ G.degree x) :
    ∃ T ≤ G, T.IsTree ∧ ¬ T.Adj x y ∧ ∃ z, z≠x ∧ z≠y ∧ T.degree z=1 := by
  let D := G.deleteEdges {s(x,y)}
  have hc : D.Connected := half_no_bridge (by omega) hg ((mem_edgeSet _).mpr e)
  have hdeg : D.neighborFinset x=(G.neighborFinset x).erase y := by
    ext i
    rw [mem_neighborFinset,mem_erase,mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff]
    rw [Sym2.eq_iff]
    have hxy := e.ne
    tauto
  have hd' : 2 ≤ D.degree x := by
    rw [← card_neighborFinset_eq_degree,hdeg,card_erase_of_mem ((mem_neighborFinset _ _ _).mpr e),
      card_neighborFinset_eq_degree]
    omega
  have hadapt (K : SimpleGraph (Fin n)) [f : Fintype (K.neighborSet x)] (hk : K.Connected)
      (hk' : 2≤K.degree x) : ∃ T ≤ K, T.IsTree ∧ 2 ≤ T.degree x := by
    apply branch_tree hk (x:=x)
    refine le_trans hk' (le_of_eq ?_)
    congr 1
    exact Subsingleton.elim _ _
  obtain ⟨T,ht,htree,hx⟩ := hadapt D hc hd'
  exact ⟨T,ht.trans (deleteEdges_le _),htree,fun h => (deleteEdges_adj.mp (ht h)).2 rfl,leaf_away hn htree hx y⟩

lemma trade (ht : T ≤ G) (he : G.Adj x y) (hn : ¬T.Adj x y) (hm : ¬H.Adj x y)
    (hzx : z≠x) (hzy : z≠y) (hleaf : T.degree z=1) :
    ∃ F ≤ G, ¬ F.Connected ∧ F ⊓ H ≤ T ∧ F.edgeSet.ncard=T.edgeSet.ncard := by
  let S := T.deleteEdges (T.incidenceSet z)
  let F := S ⊔ link x y
  have hl : link x y ≤ G := by
    intro i j e
    have h : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he
    exact he.symm
  have hst : S ≤ T := deleteEdges_le _
  have hfg : F ≤ G := sup_le (hst.trans ht) hl
  refine ⟨F,hfg,?_,?_,?_⟩
  · intro hc
    obtain ⟨i,_,e⟩ := live_of_connected hfg hc hzx
    rcases e with e|e
    · exact (deleteEdges_adj.mp e).2 ((mem_incidenceSet _ _ _).mpr (hst e))
    have h : (z=x ∧ i=y) ∨ (i=x ∧ z=y) := e.2
    exact h.elim (fun h => hzx h.1) (fun h => hzy h.2)
  · intro i j e
    rcases e with ⟨e|e,f⟩
    · exact hst e
    have h : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (hm f).elim
    exact (hm f.symm).elim
  have hinc : (T.incidenceSet z).ncard=1 := by
    rw [← hleaf,← T.card_incidenceFinset_eq_degree,← Set.ncard_coe_finset,T.coe_incidenceFinset]
  have hcard : S.edgeSet.ncard + 1=T.edgeSet.ncard := by
    rw [← hinc,show S.edgeSet=T.edgeSet \ T.incidenceSet z from edgeSet_deleteEdges _]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => h.1)
  have heq : F.edgeSet=insert s(x,y) S.edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edgeSet,Set.mem_insert_iff,mem_edgeSet,sup_adj]
      constructor
      · rintro (e|e)
        · exact Or.inr e
        have h : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl rfl
        exact Or.inl Sym2.eq_swap
      rintro (e|e)
      · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inr (link_edge he.ne)
        exact Or.inr (link_edge he.ne).symm
      exact Or.inl e
  have hn' : s(x,y)∉S.edgeSet := fun e => hn (hst ((mem_edgeSet _).mp e))
  rw [heq,Set.ncard_insert_of_notMem hn',hcard]

def enough (H F : SimpleGraph (Fin n)) :=
  Nat.card (F ⊓ H).ConnectedComponent ≤ (F \ H).edgeSet.ncard+1

lemma needed (h : F.Connected) (H : SimpleGraph (Fin n)) : enough H F := by
  apply completion
  rwa [sup_inf_sdiff]

lemma excess (hn : 4≤n) (hg : IsHalfConnected G) (hlt : H < G) :
    ∃ F ≤ G, enough H F ∧ ¬ F.Connected := by
  obtain ⟨x,y,e,hm,hd⟩ := orient_missing hn hg hlt
  obtain ⟨T,ht,htree,hne,z,hzx,hzy,hl⟩ := avoid_tree hn hg e hd
  obtain ⟨F,hf,hnc,hsub,heq⟩ := trade ht e hne hm hzx hzy hl
  refine ⟨F,hf,?_,hnc⟩
  have hc : ((F ⊓ H) ⊔ (T \ (F ⊓ H))).Connected := by
    have ha := sup_inf_sdiff T (F ⊓ H)
    rw [inf_eq_right.mpr hsub] at ha
    rw [ha];exact htree.connected
  have h1 := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hsub)
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono
    (show F ⊓ H ≤ F from inf_le_left))
  have hs : F.edgeSet \ (F.edgeSet ∩ H.edgeSet) = F.edgeSet \ H.edgeSet := by
    ext; simp only [Set.mem_sdiff,Set.mem_inter_iff];tauto
  rw [edgeSet_inf,hs] at h2
  rw [edgeSet_inf] at h1
  have he : (T \ (F ⊓ H)).edgeSet.ncard=(F \ H).edgeSet.ncard := by
    rw [edgeSet_sdiff,edgeSet_sdiff,edgeSet_inf]
    omega
  unfold enough
  rw [← he]
  exact completion hc

theorem rank_strict (hn : 4≤n) (hg : IsHalfConnected G) (hlt : H < G) :
    2^G.edgeSet.ncard < 2 * ways G (enough H) := by
  have h : connectingCount G < ways G (enough H) := by
    obtain ⟨F,hf,ha,hno⟩ := excess hn hg hlt
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun X hx => ⟨hx.1,needed hx.2 H⟩,fun ht => hno ?_⟩
    exact (ht (show F ∈ {Y | Y ≤ G ∧ enough H Y} from ⟨hf,ha⟩)).2
  unfold IsHalfConnected at hg
  omega

#print axioms avoid_tree
#print axioms trade
#print axioms excess
#print axioms rank_strict
end OMA.S_half_connected_spanning_subgraphs.Opposite
