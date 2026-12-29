import Ends

namespace Halin
open Tree

theorem joint {t : Tree} {f : Paint} {e : Input} (w : Works t f e) (eq : e.c = base) :
    Ready (t.inside f) base ∧ Fits (t.inside f) e.ext base := by
  unfold Works at w
  rw [eq] at w
  obtain ⟨_,r,_,k,_⟩ := (cut_iff _ _ _ base_inj).mp w
  exact ⟨r,k⟩

/-- A real test at the extreme port rules out its being a child of the root. -/
theorem not_child {t : Tree} (ht : t ≠ leaf) (a : Adaptive t)
    (i : I) (hi : i ≠ 0) (e : Input) (eq : e.c = base)
    (d : Pressure e 0) (o : OpenRow e i)
    (adj : (0,t.ports false i) ∈ t.edges 0) : False := by
  obtain ⟨f,w⟩ := a e
  obtain ⟨r,k⟩ := joint w eq
  have m := force w eq d
  let p := t.inside f
  obtain ⟨b,h⟩ := linked_arc (t:=t) f (.inl adj)
  change p.arc (p.p 0) b (p.p i) at h
  obtain ⟨j,rfl⟩ := m b (.inl ⟨_,h⟩)
  have ne : i ≠ j := by rintro rfl; exact r.free _ _ (p.rev h)
  exact k i _ (base_inj.ne ne) ⟨_,p.rev h,.inl (full ht r m i (Ne.symm hi))⟩ (o j ne)

/-- Every two distinct ports have no common internal neighbour. -/
theorem no_common {t : Tree} (ht : t ≠ leaf) (a : Adaptive t)
    {i j : I} (ne : i ≠ j) {v : Nat}
    (hi : Linked (t.edges 0) v (t.ports false i))
    (hj : Linked (t.edges 0) v (t.ports false j)) : False := by
  obtain ⟨f,w⟩ := a Ezero
  have r := (joint w rfl).1
  have mi := force w rfl (pressureEzero i)
  have mj := force w rfl (pressureEzero j)
  obtain ⟨b,g⟩ := linked_arc f hi
  obtain ⟨c,k⟩ := linked_arc f hj
  have n : b ≠ c := by rintro rfl; exact ne (sep ht f (r.proper g k))
  exact r.guard n g k (fullHas ht r mi (mj _ (.inl ⟨_,(t.inside f).rev k⟩)))
    (fullHas ht r mj (mi _ (.inl ⟨_,(t.inside f).rev g⟩)))

theorem depth {t : Tree} (ht : t ≠ leaf) (a : Adaptive t) :
    ∃ u v w x y z, t = node (node (node u v) w) (node x (node y z)) := by
  cases t with
  | leaf => contradiction
  | node l r =>
    have left : ∃ u v w, l = node (node u v) w := by
      cases l with
      | leaf =>
        exact (not_child ht a 1 (by decide) Etwo rfl (pressureEtwo 0 (by decide))
          openEtwo (by simp [edges,ports,first])).elim
      | node p w =>
        cases p with
        | leaf =>
          exact (no_common ht a (i:=0) (j:=1) (v:=1) (by decide)
            (.inr (by simp [edges,ports])) (.inl (by simp [edges,ports,first]))).elim
        | node u v => exact ⟨u,v,w,rfl⟩
    obtain ⟨u,v,w,rfl⟩ := left
    refine ⟨u,v,w,?_⟩
    cases r with
    | leaf =>
      exact (not_child ht a 2 (by decide) Ethree rfl (pressureEthree 0 (by decide))
        openEthree (by simp [edges,ports,last])).elim
    | node x p =>
      cases p with
      | leaf =>
        exact (no_common ht a (i:=0) (j:=2) (v:=2) (by decide)
          (.inr (by simp [edges,ports])) (.inl (by simp [edges,ports,last]))).elim
      | node y z => exact ⟨x,y,z,rfl⟩
end Halin
#print axioms Halin.depth
