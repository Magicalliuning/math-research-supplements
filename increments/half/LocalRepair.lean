import StableArrays

/-! In a successful core state, keep a maximal subset separating two
chosen old vertices. Restoring a deleted vertex with two incident edges
can then reconnect the core. The earlier cut-ratio argument of the
author uses the same maximality idea. -/
namespace OMA.S_half_connected_spanning_subgraphs.Local
open SimpleGraph Finset Cuts Retain Dom Join
open scoped Classical
variable {n : ℕ} {I : Finset (Fin n)} {G F H D : SimpleGraph (Fin n)}
variable {v x y : Fin n}

def Separating (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (x y : Fin n)
    (D : SimpleGraph (Fin n)) := ¬(rest (G \ D) I).Reachable x y

lemma rest_mono (I : Finset (Fin n)) (h : H ≤ F) : rest H I ≤ rest F I :=
  fun _ _ e => ⟨h e.1,e.2⟩

lemma add_le {u w : Fin n} (e : F.Adj u w) : link u w ≤ F := by
  intro i j h
  have hh : (i=u ∧ j=w) ∨ (j=u ∧ i=w) := h.2
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

lemma still_apart {u w : Fin n}
    (h : ¬(rest H I).Reachable x y) (h1 : ¬(rest H I).Reachable x u)
    (h2 : ¬(rest H I).Reachable x w) :
    ¬(rest (H ⊔ link u w) I).Reachable x y := by
  intro he
  have step (i j) (e : (rest (H ⊔ link u w) I).Adj i j) :
      (rest H I).Reachable x i ↔ (rest H I).Reachable x j := by
    rcases e.1 with h0|h0
    · exact reach_iff x (show (rest H I).Adj i j from ⟨h0,e.2⟩)
    have hm : (i=u ∧ j=w) ∨ (j=u ∧ i=w) := h0.2
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact iff_of_false h1 h2
    exact iff_of_false h2 h1
  exact h ((stable_reach _ _ step he).mp (Reachable.refl x))

lemma maximize (hf : F ≤ G) (hs : Separating G I x y D) :
    ∃ H ≤ F, F \ D ≤ H ∧ ¬(rest H I).Reachable x y ∧
      ∀ u w, F.Adj u w → ¬H.Adj u w → (rest (H ⊔ link u w) I).Reachable x y := by
  let P := fun H : SimpleGraph (Fin n) =>
    H ≤ F ∧ F \ D ≤ H ∧ ¬(rest H I).Reachable x y
  let S := univ.filter P
  have h0 : F \ D ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,sdiff_le,le_rfl,?_⟩
    exact fun he => hs (he.mono (rest_mono _ (sdiff_le_sdiff_right hf)))
  obtain ⟨H,hH,hm⟩ := exists_max_image S (fun J => J.edgeSet.ncard) ⟨_,h0⟩
  obtain ⟨hh,hb,hn⟩ := (mem_filter.mp hH).2
  refine ⟨H,hh,hb,hn,?_⟩
  intro u w e he
  by_contra hnot
  have hmem : H ⊔ link u w ∈ S :=
    mem_filter.mpr ⟨mem_univ _,sup_le hh (add_le e),hb.trans le_sup_left,hnot⟩
  have hlt : H.edgeSet ⊂ (H ⊔ link u w).edgeSet := by
    refine ⟨edgeSet_mono le_sup_left,?_⟩
    intro hsub
    exact he ((edgeSet_subset_edgeSet.mp hsub) (Or.inr (link_edge e.ne)))
  exact (not_lt_of_ge (hm _ hmem)) (Set.ncard_lt_ncard hlt (Set.toFinite _))

theorem cover (hf : F ≤ G) (hs : Separating G I x y D) (hc : Joined F I)
    (hx : x∉I) :
    ∃ H ≤ F, F \ D ≤ H ∧ ¬(rest H I).Reachable x y ∧
      ∀ i ∉ I, (rest H I).Reachable x i ∨ (rest H I).Reachable y i := by
  obtain ⟨H,hh,hb,hn,hm⟩ := maximize hf hs
  let P := fun i => (rest H I).Reachable x i ∨ (rest H I).Reachable y i
  have hstep (u w) (e : (rest F I).Adj u w) (hu : P u) : P w := by
    by_cases he : H.Adj u w
    · have hw : (rest H I).Reachable u w := Adj.reachable ⟨he,e.2⟩
      exact hu.imp (fun h => h.trans hw) (fun h => h.trans hw)
    have hw := hm u w e.1 he
    by_contra hp
    obtain ⟨h1,h2⟩ := not_or.mp hp
    rcases hu with h|h
    · exact still_apart (x:=y) (y:=x) (fun z => hn z.symm)
        (fun z => hn (h.trans z.symm)) h2 hw.symm
    exact still_apart hn (fun z => hn (z.trans h.symm)) h1 hw
  refine ⟨H,hh,hb,hn,?_⟩
  intro i hi
  exact (stable_reach _ P (fun u w e => ⟨hstep u w e,hstep w u e.symm⟩)
    (hc _ hx _ hi)).mp (Or.inl (Reachable.refl x))

lemma unchanged (H : SimpleGraph (Fin n)) (hv : v∈I) (x : Fin n) :
    rest (H ⊔ link v x) I = rest H I := by
  apply le_antisymm _ (rest_mono I le_sup_left)
  intro i j e
  rcases e.1 with h|h
  · exact ⟨h,e.2⟩
  have hh : (i=v ∧ j=x) ∨ (j=v ∧ i=x) := h.2
  exact hh.elim (fun h => (e.2.1 (h.1.symm ▸ hv)).elim)
    (fun h => (e.2.2 (h.1.symm ▸ hv)).elim)

theorem edit (hf : F ≤ G) (hs : Separating G I x y D) (hc : Joined F I)
    (hv : v∈I) (hx : x∉I) (hy : y∉I) (ex : G.Adj v x) (ey : G.Adj v y) :
    ∃ Q ≤ G, changes I Q ∧ F ≤ Q ⊔ (D ⊔ link v x ⊔ link v y) ∧
      Q ≤ F ⊔ (D ⊔ link v x ⊔ link v y) := by
  obtain ⟨H,hh,hb,hn,ht⟩ := cover hf hs hc hx
  let Q := H ⊔ link v x ⊔ link v y
  have hq : Q ≤ G := sup_le (sup_le (hh.trans hf) (add_le ex)) (add_le ey)
  have hi : ¬Joined Q I := by
    intro h
    have hu := h _ hx _ hy
    unfold Q at hu
    rw [unchanged _ hv y,unchanged _ hv x] at hu
    exact hn hu
  have hr : Joined Q (I.erase v) := by
    have move (i) (e : Q.Adj v i) (ho : i∉I) : (rest Q (I.erase v)).Reachable v i :=
      Adj.reachable ⟨e,notMem_erase _ _,fun hh => ho (mem_erase.mp hh).2⟩
    have hle : rest H I ≤ rest Q (I.erase v) :=
      (rest_mono I (show H ≤ Q from le_sup_left.trans le_sup_left)).trans
        (rest_anti _ (erase_subset _ _))
    have hw (i) (h : i∉I.erase v) : (rest Q (I.erase v)).Reachable v i := by
      by_cases he : i=v
      · rw [he]
      have ho : i∉I := fun hu => h (mem_erase.mpr ⟨he,hu⟩)
      rcases ht _ ho with h1|h2
      · exact (move x (.inl (.inr (link_edge ex.ne))) hx).trans (h1.mono hle)
      exact (move y (.inr (link_edge ey.ne)) hy).trans (h2.mono hle)
    exact fun _ h _ h' => (hw _ h).symm.trans (hw _ h')
  refine ⟨Q,hq,?_,?_,?_⟩
  · by_cases h : Q.Connected
    · exact ⟨I,Subset.refl _,fun he => hi (he.mp h)⟩
    exact ⟨I.erase v,erase_subset _ _,fun he => h (he.mpr hr)⟩
  · have h0 : F ≤ H ⊔ D := by rw [sup_comm];exact sdiff_le_iff.mp hb
    exact h0.trans (sup_le_sup (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left))
  unfold Q
  exact sup_le (sup_le (hh.trans le_sup_left) (le_sup_right.trans (le_sup_left.trans le_sup_right)))
    (le_sup_right.trans le_sup_right)

#print axioms maximize
#print axioms cover
#print axioms edit
end OMA.S_half_connected_spanning_subgraphs.Local
