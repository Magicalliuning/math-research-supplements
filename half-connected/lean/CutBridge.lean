import CutCap

/-! In any connected completion with a crossing edge, retain all edges
internal to each side and force that particular edge to be pivotal. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {S : Set (Fin n)} {x y z : Edges n} {a b i j : Fin n}

def allcross (S : Set (Fin n)) := (crossing ⊤ S).edgeSet.toFinset

lemma cross_iff : s(i,j) ∈ allcross S ↔ i ≠ j ∧ ¬(i ∈ S ↔ j ∈ S) := by
  unfold allcross
  rw [Set.mem_toFinset,mem_edgeSet]
  rfl

lemma adj_iff : (g x).Adj i j ↔ s(i,j) ∈ x ∧ i ≠ j := fromEdgeSet_adj _

lemma reach_prop {H : Graph n} (P : Fin n → Prop)
    (hp : ∀ i j, H.Adj i j → (P i ↔ P j)) (r : H.Reachable a b) : P a ↔ P b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact Iff.rfl
  | cons he _ ih => exact (hp _ _ he).trans ih

private lemma no_cross (hd : Disjoint x (allcross S)) :
    ∀ i j, (g x).Adj i j → (i ∈ S ↔ j ∈ S) := by
  intro u v h
  by_contra h'
  exact Finset.disjoint_left.mp hd (adj_iff.mp h).1 (cross_iff.mpr ⟨h.ne,h'⟩)

theorem some_cross (he : s(i,j) ∈ allcross S) (hc : (g y).Connected) :
    (y ∩ allcross S).Nonempty := by
  by_contra hn
  have hd : Disjoint y (allcross S) :=
    Finset.disjoint_left.mpr (fun e he hy => hn ⟨e,mem_inter.mpr ⟨he,hy⟩⟩)
  exact (cross_iff.mp he).2 (propagate hc (· ∈ S) (no_cross hd) i j)

lemma add_reaches (h : ¬(g z).Reachable a b)
    (hi : ¬(g z).Reachable a i) (hj : ¬(g z).Reachable a j) :
    ¬(g (insert s(i,j) z)).Reachable a b := by
  intro hr
  have hp : ∀ u v, (g (insert s(i,j) z)).Adj u v →
      ((g z).Reachable a u ↔ (g z).Reachable a v) := by
    intro u v h'
    obtain ⟨hm,hne⟩ := adj_iff.mp h'
    rcases mem_insert.mp hm with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    · exact reach_iff _ (adj_iff.mpr ⟨he,hne⟩)
  exact h ((reach_prop _ hp hr).mp (Reachable.refl _))

lemma finish_touch {H : Graph n} (ht : touches H a b) (h : H.Reachable a b) :
    H.Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨a,fun v => (ht v).elim id h.trans⟩

lemma reach_when_insert (e : s(i,j) ∈ allcross S) (ht : touches (g z) i j) :
    (g (insert s(i,j) z)).Connected := by
  have hm : g z ≤ g (insert s(i,j) z) := fromEdgeSet_mono (coe_subset.mpr (subset_insert _ _))
  exact finish_touch (touches_mono hm ht)
    (adj_iff.mpr ⟨mem_insert_self _ _,(cross_iff.mp e).1⟩).reachable

theorem bridge_completion (he : s(i,j) ∈ allcross S) (_hy : s(i,j) ∈ y)
    (hc : (g y).Connected) :
    ∃ z ⊆ y, z \ allcross S = y \ allcross S ∧ s(i,j) ∉ z ∧
       ¬(g z).Connected ∧ (g (insert s(i,j) z)).Connected := by
  let D := allcross S
  let L := y.powerset.filter fun z => y \ D ⊆ z ∧ ¬(g z).Reachable i j
  have hb : y \ D ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,Subset.refl _,?_⟩
    intro hr
    have hd : Disjoint (y \ D) (allcross S) :=
      Finset.disjoint_left.mpr (fun f hf => (mem_sdiff.mp hf).2)
    exact (cross_iff.mp he).2 (reach_prop (· ∈ S) (no_cross hd) hr)
  obtain ⟨z,hz,hmax⟩ := exists_max_image L Finset.card ⟨_,hb⟩
  obtain ⟨hz',hmin,hn⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have hn' : s(i,j) ∉ z :=
    fun hm => hn (adj_iff.mpr ⟨hm,(cross_iff.mp he).1⟩).reachable
  have hd : z \ D = y \ D := by
    ext f
    exact ⟨fun h => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,
       fun h => mem_sdiff.mpr ⟨hmin h,(mem_sdiff.mp h).2⟩⟩
  have max' (a b : Fin n) (ha : (g y).Adj a b)
      (h : ¬(g (insert s(a,b) z)).Reachable i j) : (g z).Adj a b := by
    have hl : insert s(a,b) z ∈ L := mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (adj_iff.mp ha).1 hsub),hmin.trans (subset_insert _ _),h⟩
    have hk := hmax _ hl
    apply adj_iff.mpr
    refine ⟨?_,ha.ne⟩
    by_contra hne
    rw [card_insert_of_notMem hne] at hk
    omega
  let P := fun v => (g z).Reachable i v ∨ (g z).Reachable j v
  have step (a b : Fin n) (ha : (g y).Adj a b) (hp : P a) : P b := by
    by_contra hpb
    obtain ⟨hi,hj⟩ := not_or.mp hpb
    rcases hp with h|h
    · have hja : ¬(g z).Reachable j a := fun he' => hn (h.trans he'.symm)
      have hji : ¬(g z).Reachable j i := fun e => hn e.symm
      have had := max' a b ha (fun hr => add_reaches hji hja hj hr.symm)
      exact hi (h.trans had.reachable)
    · have hia : ¬(g z).Reachable i a := fun he' => hn (he'.trans h.symm)
      have had := max' a b ha (add_reaches hn hia hi)
      exact hj (h.trans had.reachable)
  have ht : touches (g z) i j := fun v =>
    (propagate hc P (fun a b e => ⟨step a b e,step b a e.symm⟩) i v).mp
      (Or.inl (Reachable.refl _))
  exact ⟨z,hsub,hd,hn',fun h => hn (h i j),reach_when_insert he ht⟩

#print axioms bridge_completion
end OMA.S_half_connected_spanning_subgraphs.CutFlower
