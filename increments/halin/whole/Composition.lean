import Turn
namespace Halin.Whole
open Port Branch

variable {V W : Type} {s : Part V} {t : Part W} {l r w : Profile} {tl tr : Bool}

theorem fork_bound (b : Bound s l) (c : Bound t r) (al : Apart s tl) (ar : Apart t tr)
    (h : Step tl tr l r w) : Bound (mergePart s t l r) w := by
  refine ⟨fork_ok b c al ar h,?_,?_⟩
  · obtain ⟨eq,n,a,d,na,nd,_,_,_,hl,hr⟩ := h
    have x : label l first = label w first := hl.1
    have y : label r last = label w last := hr.1
    rintro (_|_|_) k nk g
    · rcases top_seen g with q|q|q
      · exact q.symm ▸ na
      · exact q.symm ▸ nd
      · exact (nk q).elim
    · have m := left_seen x g
      exact hl.2.2.2.2.1 _ (b.near first _ (fun e => nk (e.trans x)) m)
    · have m := right_seen y eq g
      exact hr.2.2.2.2.1 _ (c.near last _ (fun e => nk (e.trans y)) m)
  · obtain ⟨eq,n,a,d,na,nd,fa,fd,_,hl,hr⟩ := h
    have x : label l first = label w first := hl.1
    have y : label r last = label w last := hr.1
    have L := @left_seen V W s t l r w
    have R := @right_seen V W s t l r w
    obtain ⟨_,_,_,_,_,fl,lt⟩ := hl
    obtain ⟨_,_,_,_,_,fr,rt⟩ := hr
    rintro (_|_|_) k ⟨(_|u|v),e,g⟩ <;> simp only [mergePart,forkPart,triple] at e
    · obtain ⟨rfl,rfl⟩ := e
      exact fa (b.near root _ a.symm (L x g))
    · obtain ⟨rfl,rfl⟩ := e
      exact fd (c.near root _ d.symm (R y eq g))
    · obtain ⟨p,rfl⟩ := e
      have ne : first ≠ root := by decide
      apply (lt (al ne p)).2.1
      rw [← x] at g
      rcases top_seen g with q|q
      · exact (ne (b.properPins p q)).elim
      · exact q
    · rw [← x] at g
      exact fl k (b.far _ _ ⟨u,e,L x g⟩)
    · obtain ⟨p,rfl,rfl⟩ := e
      have ne : first ≠ last := by decide
      apply (lt (al ne p)).2.2
      rw [← x] at g
      exact c.near first _ (fun z => ne (b.properPins p (z.trans eq.symm))) (R y eq g)
    · obtain ⟨p,rfl⟩ := e
      have ne : last ≠ root := by decide
      apply (rt (ar ne p)).2.1
      rw [← y] at g
      rcases rflip (top_seen g) with q|q
      · exact (ne (c.properPins p q)).elim
      · exact q
    · obtain ⟨rfl,p,rfl⟩ := e
      have ne : last ≠ first := by decide
      rw [eq]
      apply (rt (ar ne p)).2.2
      rw [← y] at g
      exact b.near last _ (fun z => ne (c.properPins p (z.trans eq))) (L x g)
    · rw [← y] at g
      exact fr k (c.far _ _ ⟨v,e,R y eq g⟩)

/-- Any admissible pair of bounded child profiles produces the stated
parent profile. No distinctness restriction on the three boundary
colours of a nontrivial open fan is imposed. -/
theorem compose {x y : Tree} (u : Offers (fan x) l) (v : Offers (fan y) r)
    (h : Step (IsTip x) (IsTip y) l r w) : Offers (fan (x.node y)) w := by
  obtain ⟨s,a,b⟩ := u
  obtain ⟨t,d,c⟩ := v
  exact ⟨mergePart s t l r, on_fork a d _ _ _, fork_bound b c (apart a) (apart d) h⟩

end Halin.Whole
#print axioms Halin.Whole.compose
