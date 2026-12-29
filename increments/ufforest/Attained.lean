import Translate

namespace ForestWords.Four
open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

/-- The original simple graph statement, with no common-cycle condition. -/
def AllForests : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
    numForests G {e,f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

variable {V : Type} [Fintype V]

lemma graphReading (G : SimpleGraph V) (p : Port → V) (l : List (Edge V))
    (he : s(p 0,p 1) ∈ G.edgeSet) (hf : s(p 2,p 3) ∈ G.edgeSet)
    (hne : s(p 0,p 1) ≠ s(p 2,p 3))
    (eq : ForestWords.edgeSet l = G.edgeSet \ {s(p 0,p 1),s(p 2,p 3)})
    (cl : clean (marks p ++ l)) (inj : Function.Injective p) :
    GraphSign G s(p 0,p 1) s(p 2,p 3) ↔
      0 ≤ reducedGap (compact (signature p l)) := by
  rw [signIdentity, mul_nonneg_iff_of_pos_left (pow_pos (topPositive inj _) 2),
    realDefect p l cl,graphSign_iff G _ _ he hf hne]
  have h0 : ForestWords.edgeSet ([] : List (Edge V)) = ∅ := by ext; simp [ForestWords.edgeSet]
  have h1 (x y : V) : ForestWords.edgeSet [(x,y)] = {s(x,y)} := by
    ext; simp [ForestWords.edgeSet,lab]
  rw [headEdge (p 0,p 1) [(p 2,p 3)],h0,h1 (p 0) (p 1),h1 (p 2) (p 3),eq,sub_nonneg]
  rfl

omit [Fintype V] in
lemma realSet (l : List (Edge V)) (h : clean l) :
    (fromEdgeSet (ForestWords.edgeSet l)).edgeSet = ForestWords.edgeSet l := by
  ext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet,fromEdgeSet_adj]
    refine ⟨And.left,fun hz => ⟨hz,?_⟩⟩
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hz
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.1 u hu
    exact (h.1 u hu).symm

theorem fromAll (h : AllForests) : ∀ z, Attained z → 0 ≤ reducedGap z := by
  rintro z ⟨V,inst,p,l,inj,cl,rfl⟩
  let _ := inst
  let e := s(p 0,p 1)
  let f := s(p 2,p 3)
  let G := fromEdgeSet (ForestWords.edgeSet (marks p ++ l))
  have eq : G.edgeSet = insert e (insert f (ForestWords.edgeSet l)) := by
    rw [show G.edgeSet = _ from realSet _ cl]
    exact (headEdge _ _).trans (congrArg (insert e) (headEdge _ _))
  have he : e ∈ G.edgeSet := by rw [eq]; simp
  have hf : f ∈ G.edgeSet := by rw [eq]; simp
  have dups : (e :: f :: l.map lab).Nodup := cl.2
  simp only [List.nodup_cons,List.mem_cons,not_or] at dups
  have ne := dups.1.1
  have em : e ∉ ForestWords.edgeSet l := dups.1.2
  have fm : f ∉ ForestWords.edgeSet l := dups.2.1
  have back : ForestWords.edgeSet l = G.edgeSet \ {e,f} := by
    rw [eq]
    ext x
    by_cases a : x = e
    · simp [a,em]
    by_cases b : x = f
    · simp [b,fm]
    simp [a,b]
  exact (graphReading G p l he hf ne back cl inj).mp (h V G _ _ he hf ne)

theorem toAll (h : ∀ z, Attained z → 0 ≤ reducedGap z) : AllForests := by
  intro V _ G e f he hf ne
  change GraphSign G e f
  by_cases touch : ∃ i ∈ e, i ∈ f
  · obtain ⟨x,hx,hy⟩ := touch
    apply (graphSign_iff G e f he hf ne).mpr
    have t := ForestRoots.pinned G ∅ (G.edgeSet \ {e,f}) e f (Set.empty_disjoint _) he hf ne
      (by simp) (by simp) ⟨x,hx,x,hy,.rfl⟩
    dsimp only at t
    rw [show insert e (∅ : Set (Sym2 V)) = {e} by ext; simp,
        show insert f (∅ : Set (Sym2 V)) = {f} by ext; simp] at t
    exact t
  push Not at touch
  induction e using Sym2.ind with | _ a b =>
  induction f using Sym2.ind with | _ c d =>
  obtain ⟨p,l,inj,rfl,rfl,rfl,rfl,eq,cl⟩ := actualBackground G a b c d he hf ne touch
  exact (graphReading G p l he hf ne eq cl inj).mpr (h _ ⟨V,inferInstance,p,l,inj,cl,rfl⟩)

theorem root_iff : AllForests ↔ ∀ z, Attained z → 0 ≤ reducedGap z :=
  ⟨fromAll,toAll⟩

end ForestWords.Four
