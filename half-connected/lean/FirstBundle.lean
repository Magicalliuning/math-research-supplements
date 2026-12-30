import BranchCounts

/-! At the first minimum cut either two genuinely different arms
start, or the cut is a parallel bundle between fixed-open components. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {W R X D : Edges n} {s t i j v w : Fin n}

structure Bundle (W D : Edges n) (s v : Fin n) : Prop where
  nonempty : D.Nonempty
  edges : ∀ e ∈ D, ∃ i j, e = s(i,j) ∧ (g W).Reachable s i ∧ (g W).Reachable v j ∧ i ≠ j

lemma out_end {e : Sym2 (Fin n)} (h : e ∈ cut R (side s (g W))) :
    ∃ i v, e = s(i,v) ∧ i ∈ side s (g W) ∧ s ∉ side v (g W) ∧ (g R).Adj i v := by
  revert h
  refine Sym2.inductionOn e ?_
  intro a b h
  obtain ⟨he,hne⟩ := cut_iff.mp h
  by_cases ha : a ∈ side s (g W)
  · exact ⟨a,b,rfl,ha,fun hb => hne (iff_of_true ha (Reachable.symm hb)),he⟩
  have hb : b ∈ side s (g W) := by by_contra hn; exact hne (iff_of_false ha hn)
  exact ⟨b,a,Sym2.eq_swap,hb,fun h => ha (Reachable.symm h),he.symm⟩

lemma fork_or_bundle (hd : (cut R (side s (g W))).Nonempty) :
    (∃ i v j w, Fork W R s i v j w) ∨
    (∃ v, Bundle W (cut R (side s (g W))) s v) := by
  by_cases hf : ∃ i v j w, Fork W R s i v j w
  · exact Or.inl hf
  obtain ⟨e,he⟩ := hd
  obtain ⟨i,v,_,hi,hv,ha⟩ := out_end he
  refine Or.inr ⟨v,⟨e,he⟩,?_⟩
  intro f hm
  obtain ⟨j,w,heq,hj,hw,hb⟩ := out_end hm
  have hy : w ∈ side v (g W) := by
    by_contra h
    exact hf ⟨i,v,j,w,hi,hj,ha,hb,hv,hw,h⟩
  exact ⟨j,w,heq,hj,hy,hb.ne⟩

lemma fork_width (h : Fork W R s i v j w) : 2 ≤ (cut R (side s (g W))).card := by
  have a : s(i,v) ∈ cut R (side s (g W)) :=
    cut_iff.mpr ⟨h.he,fun e => h.hv (Reachable.symm (e.mp h.hi))⟩
  have b : s(j,w) ∈ cut R (side s (g W)) :=
    cut_iff.mpr ⟨h.hf,fun e => h.hw (Reachable.symm (e.mp h.hj))⟩
  by_contra! hn
  have eq := card_le_one.mp (by omega : (cut R (side s (g W))).card ≤ 1) _ a _ b
  rcases Sym2.eq_iff.mp eq with ⟨_,rfl⟩|⟨rfl,rfl⟩
  · exact h.ne (side_self _ _)
  exact h.hv (Reachable.symm h.hj)

lemma empty_reach (h : (g (∅ : Edges n)).Reachable s v) : s = v := by
  have hp : stable (∅ : Edges n) {s} := by
    intro i j h
    have he := (adj_iff.mp h).1
    simp at he
  have hh := (hp.reach h).mp (Set.mem_singleton s)
  exact (Set.mem_singleton_iff.mp hh).symm

theorem simple_bundle (h : Bundle ∅ D s v) : D.card ≤ 1 := by
  have he (e) (he : e ∈ D) : e = s(s,v) := by
    obtain ⟨i,j,rfl,hi,hj,_⟩ := h.edges e he
    rw [empty_reach hi,empty_reach hj]
  exact card_le_one.mpr fun e he' f hf => (he _ he').trans (he _ hf).symm

lemma Bundle.link (h : Bundle W D s v) (hw : W ⊆ X) (hx : (X ∩ D).Nonempty) :
    (g X).Reachable s v := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨hx,hd⟩ := mem_inter.mp he
  obtain ⟨i,j,rfl,hi,hj,hn⟩ := h.edges _ hd
  exact ((hi.mono (grow hw)).trans (adj_iff.mpr ⟨hx,hn⟩).reachable).trans
    (hj.mono (grow hw)).symm

lemma Bundle.propagate (h : Bundle W D s v) (hw : W ⊆ X)
    (P : Fin n → Prop) (hp : ∀ i j, (g X).Adj i j → (P i ↔ P j)) (hl : P s ↔ P v) :
    ∀ i j, (g (X ∪ D)).Adj i j → (P i ↔ P j) := by
  intro i j he
  rcases mem_union.mp (adj_iff.mp he).1 with hm|hm
  · exact hp _ _ (adj_iff.mpr ⟨hm,he.ne⟩)
  obtain ⟨a,b,eq,ha,hb,_⟩ := h.edges _ hm
  have e := ((reach_prop P hp (ha.mono (grow hw))).symm.trans hl).trans
    (reach_prop P hp (hb.mono (grow hw)))
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

lemma Bundle.covers (h : Bundle W D s v) (hw : W ⊆ X) (hc : joins (X ∪ D)) :
    touches (g X) s v := by
  let P := fun i => (g X).Reachable s i ∨ (g X).Reachable v i
  have hp : ∀ i j, (g X).Adj i j → (P i ↔ P j) :=
    fun i j ha => or_congr (reach_iff _ ha) (reach_iff _ ha)
  have hs : P s := Or.inl (Reachable.refl _)
  have hv : P v := Or.inr (Reachable.refl _)
  exact fun i => (Join.propagate hc P (h.propagate hw P hp (iff_of_true hs hv)) s i).mp hs

#print axioms fork_or_bundle
#print axioms simple_bundle
end OMA.S_half_connected_spanning_subgraphs.CutFlower
