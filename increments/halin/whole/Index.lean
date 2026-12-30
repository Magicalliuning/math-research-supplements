import SixVertices

namespace Halin.Whole
open Tree
variable {V : Type} {A : V → V → Prop}

def Index (A : V → V → Prop) (q : Nat) :=
  Colourable A q ∧ ∀ r, r < q → ¬Colourable A r

theorem more {q r} (h : Colourable A q) (n : q ≤ r) : Colourable A r := by
  obtain ⟨E,g,s⟩ := h
  let f : Fin q → Fin r := Fin.castLE n
  have inj : Function.Injective f := fun _ _ k => Fin.ext (congrArg (fun i : Fin r => i.val) k)
  let F := fun x a y => ∃ b, E x b y ∧ f b = a
  refine ⟨F,⟨?_,?_,?_⟩,?_,?_⟩
  · rintro x a y ⟨b,e,rfl⟩
    exact ⟨_,g.rev e,rfl⟩
  · rintro x a b y ⟨i,e,rfl⟩ ⟨j,d,rfl⟩
    exact congrArg f (g.unique e d)
  · funext x y
    rw [← g.support]
    apply propext
    constructor
    · exact fun ⟨_,b,e,_⟩ => ⟨b,e⟩
    · exact fun ⟨b,e⟩ => ⟨_,b,e,rfl⟩
  · rintro x a y z ⟨b,e,rfl⟩ ⟨c,d,k⟩
    rw [inj k] at d
    exact s.1 e d
  · rintro x a y b z ne ⟨i,e,rfl⟩ ⟨j,d,rfl⟩ ⟨u,o,q,p⟩ ⟨v,t,l,k⟩
    rw [inj p] at q
    rw [inj k] at l
    exact s.2 (mt (congrArg f) ne) e d ⟨u,q⟩ ⟨v,l⟩

theorem five_iff {t : Tree} (h : t ≠ leaf) :
    Index (Graph t) 5 ↔ Colourable (Graph t) 5 :=
  ⟨And.left,fun w => ⟨w,fun _ k d => four_impossible h (more d (by omega))⟩⟩

theorem size_one {t : Tree} (h : t.size = 1) : t = leaf := by
  cases t with
  | leaf => rfl
  | node l r =>
    simp only [size] at h
    have := l.positive
    have := r.positive
    omega

theorem size_two {t : Tree} (h : t.size = 2) : t = node leaf leaf := by
  cases t with
  | leaf => contradiction
  | node l r =>
    simp only [size] at h
    have := l.positive
    have := r.positive
    rw [size_one (t:=l) (by omega),size_one (t:=r) (by omega)]

theorem size_three {t : Tree} (h : t.size = 3) : t = smallL ∨ t = smallR := by
  cases t with
  | leaf => contradiction
  | node l r =>
    simp only [size] at h
    have := l.positive
    have := r.positive
    by_cases d : l.size = 1
    · rw [size_one d,size_two (t:=r) (by omega)]
      exact .inl rfl
    · rw [size_two (t:=l) (by omega),size_one (t:=r) (by omega)]
      exact .inr rfl

theorem prism_index {t : Tree} (h : t.size = 3) : Index (Graph t) 6 := by
  have a : ¬Colourable (Graph t) 5 ∧ Colourable (Graph t) 6 := by
    rcases size_three h with rfl|rfl
    · exact small_left
    · exact small_right
  exact ⟨a.2,fun _ n w => a.1 (more w (by omega))⟩
end Halin.Whole
#print axioms Halin.Whole.prism_index
#print axioms Halin.Whole.five_iff
