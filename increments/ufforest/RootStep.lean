import RootCut

namespace ForestRoots
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
    {P B : Edges V} {S : Finset V} {i y : V}

lemma portSeparated {F : Edges V} {e : V × V} (he : e ∈ ports P B i)
    (hy : y ∈ S) (hi : i ∉ S) (hf : F ∈ tied P B (insert i S) y e.2) :
    ¬ (fromEdgeSet F).Reachable e.1 e.2 := by
  have h := hf.1
  rw [poolInsert _ _ _ _ hi] at h
  exact fun r => h.2 y hy
    (((portMem.mp he).2.1.mono (fromEdgeSet_mono h.1.1)).trans (r.trans hf.2))

lemma portMissing {F : Edges V} {e : V × V} (he : e ∈ ports P B i)
    (hy : y ∈ S) (hi : i ∉ S) (hf : F ∈ tied P B (insert i S) y e.2) :
    s(e.1,e.2) ∉ F := fun hg => portSeparated he hy hi hf
      (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨hg,(portProps he).1⟩))

lemma putBack {F : Edges V} {e : V × V} (he : e ∈ ports P B i)
    (hy : y ∈ S) (hi : i ∉ S) (hf : F ∈ tied P B (insert i S) y e.2) :
    insert s(e.1,e.2) F ∈ tied P B S y i := by
  have hp := hf.1
  rw [poolInsert _ _ _ _ hi] at hp
  have hu := (portMem.mp he).2.1.mono (fromEdgeSet_mono hp.1.1)
  have hn := (portProps he).1
  refine ⟨⟨hp.1.1.trans (Set.subset_insert _ _),
      Set.insert_subset (Or.inr (portMem.mp he).1) hp.1.2.1,
      (insert_iff _ _ _ hn (portMissing he hy hi hf)).mpr
        ⟨hp.1.2.2.1,portSeparated he hy hi hf⟩,?_⟩,
      (reachAdd _ _ _ _ _ hn).mpr (Or.inr (Or.inl ⟨hu,hf.2⟩))⟩
  intro x hx z hz r
  rcases (reachAdd _ _ _ _ _ hn).mp r with h | ⟨h,_⟩ | ⟨_,h⟩
  · exact hp.1.2.2.2 _ hx _ hz h
  · exact (hp.2 x hx (hu.trans h.symm)).elim
  · exact (hp.2 z hz (hu.trans h)).elim

lemma countExits (hy : y ∈ S) (h : 0 < ((free P B S i).ncard : ℤ)) :
    ((tied P B S y i).ncard : ℤ) =
    ∑ e ∈ ports P B i, ((tied P B (insert i S) y e.2).ncard : ℤ) := by
  have av := pinAvoid P B S i h
  have hi : i ∉ S := fun hm => av i hm .rfl
  apply countParts (ports P B i) (tied P B S y i)
    (fun e => tied P B (insert i S) y e.2) (fun e F => insert s(e.1,e.2) F)
  · exact fun _ he _ hf => putBack he hy hi hf
  · intro e he F hf k hk H hh eq
    have ht := putBack he hy hi hf
    obtain ⟨p,hp,mem,out⟩ := exitEdge ht.1.2.1 ht.2 (av y hy)
    have bf := hf.1
    have bh := hh.1
    rw [poolInsert _ _ _ _ hi] at bf bh
    have ep := uniqueExit hp mem out he bf.1.1 (bf.2 y hy) rfl
    have kp := uniqueExit hp mem out hk bh.1.1 (bh.2 y hy) eq.symm
    have ek := ep.symm.trans kp
    clear kp
    subst k
    have h1 := portMissing he hy hi hf
    have h2 := portMissing he hy hi hh
    refine ⟨rfl,?_⟩
    ext g
    by_cases hg : g = s(e.1,e.2)
    · simp [hg,h1,h2]
    have hg' : g ∈ insert s(e.1,e.2) F ↔ g ∈ insert s(e.1,e.2) H := by rw [eq]
    simpa [hg] using hg'
  · exact fun _ ht => cutOut ht hy h

noncomputable def data (P B : Edges V) : Recursion V where
  Z S := (pool P B S).ncard
  A S i := (free P B S i).ncard
  M S y i := (tied P B S y i).ncard
  L := ports P B
  nonneg _ := Int.natCast_nonneg _
  extend S i := by
    apply Int.ofNat_le.mpr
    refine Set.ncard_le_ncard ?_
    exact fun F h => ⟨h.1,h.2.1,h.2.2.1,
      h.2.2.2.mono (Set.Subset.rfl) (Finset.subset_insert i S)⟩
  bounds S i := ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr
    (Set.ncard_le_ncard (show free P B S i ⊆ pool P B S from fun _ h => h.1))⟩
  fresh S i hi := by rw [poolInsert _ _ _ _ hi]
  old S i hi := by
    have h : free P B S i = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ k => k.2 i hi .rfl)
    simp [h]
  part := cardParts P B
  weight S y i := ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr
    (Set.ncard_le_ncard (show tied P B S y i ⊆ pool P B S from fun _ h => h.1))⟩
  forced := forcedPin P B
  step _ _ _ hy hh := countExits hy hh

theorem rootComparison (P B : Edges V) (S : Finset V) (j : V) (hj : j ∉ S) :
    (∀ i, (pool P B S).ncard * (free P B (insert j S) i).ncard ≤
      (pool P B (insert j S)).ncard * (free P B S i).ncard) ∧
    (∀ y ∈ S, ∀ i, (pool P B S).ncard * (tied P B (insert j S) y i).ncard ≤
      (pool P B (insert j S)).ncard * (tied P B S y i).ncard) := by
  have c := (data P B).compare S j hj
  simp only [data] at c
  exact_mod_cast c

end ForestRoots
