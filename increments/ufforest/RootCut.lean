import RootGraph

/- The two reachability helpers are adapted from UFResponse and UFJoining
in the earlier uniform-forests supplement of 28 December 2026. -/
namespace ForestRoots
open SimpleGraph
variable {V : Type}
theorem insert_iff (T : Set (Sym2 V)) (a b : V)
    (hne : a ≠ b) (hna : s(a,b) ∉ T) :
    (fromEdgeSet (insert s(a,b) T)).IsAcyclic ↔
      (fromEdgeSet T).IsAcyclic ∧ ¬ (fromEdgeSet T).Reachable a b := by
  rw [show insert s(a,b) T = T ∪ {s(a,b)} by ext i; simp [or_comm], fromEdgeSet_union]
  change (fromEdgeSet T ⊔ edge a b).IsAcyclic ↔ _
  rw [isAcyclic_sup_fromEdgeSet_iff]
  simp [hne,fromEdgeSet_adj,hna]

theorem via_new_edge (H : SimpleGraph V) (a b c d : V) (hab : a ≠ b) :
    (H ⊔ edge a b).Reachable c d ↔ H.Reachable c d ∨
      H.Reachable c a ∧ H.Reachable b d ∨ H.Reachable c b ∧ H.Reachable a d := by
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Or.inl .rfl
    | @tail i j _ hij ih =>
        rw [sup_adj] at hij
        rcases hij with h | h
        · rcases ih with v | ⟨v,w⟩ | ⟨v,w⟩
          · exact Or.inl (v.trans h.reachable)
          · exact Or.inr (Or.inl ⟨v,w.trans h.reachable⟩)
          · exact Or.inr (Or.inr ⟨v,w.trans h.reachable⟩)
        · rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · rcases ih with v | ⟨v,_⟩ | ⟨v,_⟩
            · exact Or.inr (Or.inl ⟨v,.rfl⟩)
            · exact Or.inr (Or.inl ⟨v,.rfl⟩)
            · exact Or.inl v
          · rcases ih with v | ⟨v,_⟩ | ⟨v,_⟩
            · exact Or.inr (Or.inr ⟨v,.rfl⟩)
            · exact Or.inl v
            · exact Or.inr (Or.inr ⟨v,.rfl⟩)
  · have he : (H ⊔ edge a b).Reachable a b :=
      Adj.reachable ((sup_adj _ _ _ _).mpr (Or.inr (by simp [edge_adj,hab])))
    rintro (v | ⟨v,w⟩ | ⟨v,w⟩)
    · exact v.mono le_sup_left
    · exact (v.mono le_sup_left).trans (he.trans (w.mono le_sup_left))
    · exact (v.mono le_sup_left).trans (he.symm.trans (w.mono le_sup_left))

lemma reachAdd (T : Edges V) (u v x y : V) (hne : u ≠ v) :
    (fromEdgeSet (insert s(u,v) T)).Reachable x y ↔
      (fromEdgeSet T).Reachable x y ∨
      (fromEdgeSet T).Reachable x u ∧ (fromEdgeSet T).Reachable v y ∨
      (fromEdgeSet T).Reachable x v ∧ (fromEdgeSet T).Reachable u y := by
  rw [show insert s(u,v) T = T ∪ {s(u,v)} by ext; simp [or_comm],fromEdgeSet_union]
  exact via_new_edge _ u v x y hne

def outside (P F : Edges V) (i : V) :=
  {g ∈ F | ∀ x ∈ g, ¬ (fromEdgeSet P).Reachable i x}

variable [Fintype V] [DecidableEq V] {P B : Edges V} {S : Finset V} {i y : V}

lemma portMem {e : V × V} : e ∈ ports P B i ↔
    s(e.1,e.2) ∈ B ∧ (fromEdgeSet P).Reachable i e.1 ∧ ¬(fromEdgeSet P).Reachable i e.2 := by
  classical
  simp [ports]

lemma portProps {e : V × V} (he : e ∈ ports P B i) :
    e.1 ≠ e.2 ∧ s(e.1,e.2) ∉ P := by
  obtain ⟨_,h,k⟩ := portMem.mp he
  have hn : e.1 ≠ e.2 := fun eq => k (eq ▸ h)
  exact ⟨hn, fun g => k (h.trans (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨g,hn⟩)))⟩

/-- Last exit from the pinned component. The remaining walk avoids
every vertex of that component. -/
lemma exitEdge {F : Edges V} (sub : F ⊆ P ∪ B) (h : (fromEdgeSet F).Reachable i y)
    (hy : ¬ (fromEdgeSet P).Reachable i y) :
    ∃ e ∈ ports P B i, s(e.1,e.2) ∈ F ∧ (fromEdgeSet (outside P F i)).Reachable e.2 y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact (hy .rfl).elim
  | @tail u v _ huv ih =>
    obtain ⟨hg,hn⟩ := (fromEdgeSet_adj _).mp huv
    by_cases hu : (fromEdgeSet P).Reachable i u
    · have he : s(u,v) ∉ P := fun h => hy
        (hu.trans (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨h,hn⟩)))
      exact ⟨(u,v),portMem.mpr ⟨(sub hg).resolve_left he,hu,hy⟩,hg,.rfl⟩
    · obtain ⟨e,he,hm,r⟩ := ih hu
      have edge : (fromEdgeSet (outside P F i)).Adj u v := by
        refine (fromEdgeSet_adj _).mpr ⟨⟨hg,?_⟩,hn⟩
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl|rfl
        · exact hu
        · exact hy
      exact ⟨e,he,hm,r.trans edge.reachable⟩

/-- A return from the same component on a second port would put the
new vertex in the old rooted tree even before the edge was inserted. -/
lemma uniqueExit {T F : Edges V} {e k : V × V}
    (he : e ∈ ports P B i) (hT : s(e.1,e.2) ∈ T)
    (hr : (fromEdgeSet (outside P T i)).Reachable e.2 y)
    (hk : k ∈ ports P B i) (hF : P ⊆ F) (hn : ¬(fromEdgeSet F).Reachable i y)
    (back : insert s(k.1,k.2) F = T) : e = k := by
  have out : outside P T i ⊆ F := by
    intro g hg
    have member := hg.1
    rw [← back] at member
    rcases Set.mem_insert_iff.mp member with rfl|h
    · exact (hg.2 k.1 (Sym2.mem_mk_left _ _) (portMem.mp hk).2.1).elim
    exact h
  rw [← back] at hT
  rcases Set.mem_insert_iff.mp hT with eq|inF
  · rcases Sym2.eq_iff.mp eq with ⟨h,j⟩|⟨h,_⟩
    · exact Prod.ext h j
    · exact ((portMem.mp hk).2.2 (h ▸ (portMem.mp he).2.1)).elim
  · have adj : (fromEdgeSet F).Adj e.1 e.2 :=
      (fromEdgeSet_adj _).mpr ⟨inF,(portProps he).1⟩
    exact (hn (((portMem.mp he).2.1.mono (fromEdgeSet_mono hF)).trans
      (adj.reachable.trans (hr.mono (fromEdgeSet_mono out))))).elim


lemma cutOut {T : Edges V} (hT : T ∈ tied P B S y i) (hy : y ∈ S)
    (h : 0 < ((free P B S i).ncard : ℤ)) :
    ∃ e ∈ ports P B i, ∃ F ∈ tied P B (insert i S) y e.2, insert s(e.1,e.2) F = T := by
  have av := pinAvoid P B S i h
  have hi : i ∉ S := fun hi => av _ hi .rfl
  obtain ⟨e,he,hg,r⟩ := exitEdge hT.1.2.1 hT.2 (av _ hy)
  let F := T \ {s(e.1,e.2)}
  have sub : F ⊆ T := Set.sdiff_subset
  have hf : P ⊆ F := fun x hx => ⟨hT.1.1 hx,fun eq =>
    (portProps he).2 ((show x = s(e.1,e.2) from eq) ▸ hx)⟩
  have hout : outside P T i ⊆ F := by
    intro g hq
    refine ⟨hq.1,?_⟩
    intro eg
    have eq : g = s(e.1,e.2) := eg
    subst g
    exact hq.2 _ (Sym2.mem_mk_left _ _) (portMem.mp he).2.1
  have ry := r.mono (fromEdgeSet_mono hout)
  have back : insert s(e.1,e.2) F = T := by
    unfold F
    rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hg]
  have gap : ¬ (fromEdgeSet F).Reachable e.1 e.2 := by
    have ac := hT.1.2.2.1
    rw [← back] at ac
    exact ((insert_iff F _ _ (portProps he).1 (fun a => a.2 rfl)).mp ac).2
  refine ⟨e,he,F,⟨?_,ry⟩,back⟩
  rw [poolInsert _ _ _ _ hi]
  refine ⟨⟨hf,sub.trans hT.1.2.1,hT.1.2.2.1.anti (fromEdgeSet_mono sub),
    hT.1.2.2.2.mono sub (Finset.Subset.refl _)⟩,?_⟩
  intro x hx rx
  have eq := hT.1.2.2.2 x hx y hy
    ((rx.mono (fromEdgeSet_mono sub)).symm.trans hT.2)
  subst x
  exact gap (((portMem.mp he).2.1.mono (fromEdgeSet_mono hf)).symm.trans (rx.trans ry.symm))

end ForestRoots
