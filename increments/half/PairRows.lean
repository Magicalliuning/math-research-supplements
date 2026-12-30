import PairEvents

/-! A common core with any mixture of single vertices and adjacent
pairs. Each outside block has its own fair edge choices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset FairStates Tune Join
open scoped Classical
variable {n r k t : ℕ} {G F : SimpleGraph (Fin n)}
variable {a : Fin r ↪ Fin n} {x y : Fin k → Fin n}

def member (x y : Fin k → Fin n) (i : Fin k) (s : Fin n) := s=x i ∨ s=y i

structure Rows (G : SimpleGraph (Fin n)) (a : Fin r ↪ Fin n)
    (x y : Fin k → Fin n) : Prop where
  cover : ∀ v, (∃ j,a j=v) ∨ ∃ i, member x y i v
  separate : ∀ i j v, member x y i v → member x y j v → i=j
  left : ∀ i j, G.Adj (x i) (a j)
  right : ∀ i j, G.Adj (y i) (a j)
  internal : ∀ i, x i≠y i → G.Adj (x i) (y i)
  fromLeft : ∀ i v, G.Adj (x i) v → (∃ j,a j=v) ∨ v=y i
  fromRight : ∀ i v, G.Adj (y i) v → (∃ j,a j=v) ∨ v=x i

lemma located {i : Fin k} {e : Sym2 (Fin n)} (he : e∈support a (x i) (y i)) :
    ∃ u v, e=s(u,v) ∧ member x y i u ∧ (member x y i v ∨ ∃ j,a j=v) := by
  rcases he with (⟨j,rfl⟩|⟨j,rfl⟩)|he
  · exact ⟨_,_,rfl,.inl rfl,.inr ⟨j,rfl⟩⟩
  · exact ⟨_,_,rfl,.inr rfl,.inr ⟨j,rfl⟩⟩
  exact ⟨x i,y i,he,.inl rfl,.inl (.inr rfl)⟩

lemma outside (h : Rows G a x y) {i : Fin k} {v : Fin n} (hv : member x y i v)
    (j : Fin r) : v≠a j := by
  rcases hv with rfl|rfl
  · exact (h.left i j).ne
  exact (h.right i j).ne

lemma distinct_support (h : Rows G a x y) {i j : Fin k} (hne : i≠j) :
    Disjoint (support a (x i) (y i)) (support a (x j) (y j)) := by
  apply Set.disjoint_left.mpr
  intro e hi hj
  obtain ⟨u,v,he,hu,_⟩ := located hi
  obtain ⟨w,z,hf,hw,hz⟩ := located hj
  rcases Sym2.eq_iff.mp (he.symm.trans hf) with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact hne (h.separate i j u hu hw)
  rcases hz with hz|⟨l,hl⟩
  · exact hne (h.separate i j _ hu hz)
  exact outside h hu l hl.symm

theorem all_served (h : Rows G a x y) :
    pr G (fun F => ∀ i, served a (x i) (y i) F)=keep r^k := by
  have he := all_prob G univ (fun i => served a (x i) (y i))
    (fun i => support a (x i) (y i))
    (fun i _ => served_dep _ _ _) (fun _ _ _ _ hh => distinct_support h hh)
  simp only [mem_univ,forall_const] at he
  rw [he]
  have hh (i : Fin k) : pr G (served a (x i) (y i)) = keep r :=
    served_rate (h.left i) (h.right i) (h.internal i)
  simp only [hh,prod_const,card_univ,Fintype.card_fin]

lemma necessary (h : Rows G a x y) (o : Fin r) (hf : F≤G) (hc : F.Connected)
    (i : Fin k) : served a (x i) (y i) F := by
  have hl : direct a (x i) F ∨ F.Adj (x i) (y i) := by
    obtain ⟨w,e,he⟩ := live_of_connected hf hc (h.left i o).ne
    rcases h.fromLeft i w e with ⟨j,rfl⟩|rfl
    · exact .inl ⟨j,he⟩
    exact .inr he
  have hr : direct a (y i) F ∨ F.Adj (x i) (y i) := by
    obtain ⟨w,e,he⟩ := live_of_connected hf hc (h.right i o).ne
    rcases h.fromRight i w e with ⟨j,rfl⟩|rfl
    · exact .inl ⟨j,he⟩
    exact .inr he.symm
  have hd : direct a (x i) F ∨ direct a (y i) F := by
    by_contra hn
    have hs (u v) (e : F.Adj u v) (hu : member x y i u) : member x y i v := by
      rcases hu with rfl|rfl
      · rcases h.fromLeft i v (hf e) with ⟨j,rfl⟩|rfl
        · exact (hn (.inl ⟨j,e⟩)).elim
        exact .inr rfl
      rcases h.fromRight i v (hf e) with ⟨j,rfl⟩|rfl
      · exact (hn (.inr ⟨j,e⟩)).elim
      exact .inl rfl
    have hh := propagate hc (member x y i)
      (fun u v e => ⟨hs u v e,hs v u e.symm⟩) (x i) (a o)
    exact outside h (hh.mp (.inl rfl)) o rfl
  unfold served
  tauto

lemma restore (h : Rows G a x y) (o : Fin r) (hw : ∀ i, served a (x i) (y i) F)
    (ht : Together a o F) : F.Connected := by
  have hd (s : Fin n) (he : direct a s F) : F.Reachable (a o) s := by
    obtain ⟨j,hj⟩ := he
    exact (ht j).trans hj.symm.reachable
  have hb (i : Fin k) : F.Reachable (a o) (x i) ∧ F.Reachable (a o) (y i) := by
    rcases hw i with ⟨hx,hy⟩|⟨e,he|he⟩
    · exact ⟨hd _ hx,hd _ hy⟩
    · exact ⟨hd _ he,(hd _ he).trans e.reachable⟩
    exact ⟨(hd _ he).trans e.symm.reachable,hd _ he⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨a o,fun v => ?_⟩
  rcases h.cover v with ⟨j,rfl⟩|⟨i,hi⟩
  · exact ht j
  rcases hi with rfl|rfl
  · exact (hb i).1
  exact (hb i).2

theorem mixed_estimate (h : Rows G a x y) (o : Fin r) (w : Fin t ↪ Fin n)
    (hw : ∀ i j, G.Adj (a i) (w j)) :
    keep r^k-r*(3/4:ℝ)^t ≤ rel G ∧ rel G ≤ keep r^k := by
  rw [← all_served h]
  have hd := PowerTable.via_common a w hw o
  refine ⟨sub_le_iff_le_add.mpr ?_,pr_mono (fun _ hf hc => necessary h o hf hc)⟩
  refine le_trans ?_ ((FairStates.union _ _ _).trans (add_le_add le_rfl hd))
  exact pr_mono (fun _ _ hp => or_iff_not_imp_right.mpr (fun hn =>
    restore h o hp (Classical.byContradiction hn)))

lemma injection (h : Rows G a x y) : Function.Injective x := by
  intro i j he
  exact h.separate i j (x i) (.inl rfl) (.inl he)

theorem mixed_window (h : Rows G a x y) (o : Fin r) :
    keep r^k-r*(3/4:ℝ)^k ≤ rel G ∧ rel G ≤ keep r^k :=
  mixed_estimate h o ⟨x,injection h⟩ (fun i j => (h.left j i).symm)

#print axioms all_served
#print axioms necessary
#print axioms restore
#print axioms mixed_estimate
#print axioms mixed_window
end OMA.S_half_connected_spanning_subgraphs.Clone
