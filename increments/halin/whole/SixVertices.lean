import Prism

namespace Halin.Whole
open Branch Tree Port

variable {V W : Type} {A : V → V → Prop} {B : W → W → Prop}

theorem restrict {q} (h : Colourable B q) (f : V → W)
    (inj : Function.Injective f) (symm : ∀ ⦃x y⦄, A x y → A y x)
    (edge : ∀ ⦃x y⦄, A x y → B (f x) (f y)) : Colourable A q := by
  obtain ⟨E,g,s⟩ := h
  let F := fun x a y => A x y ∧ E (f x) a (f y)
  refine ⟨F,⟨fun _ _ _ e => ⟨symm e.1,g.rev e.2⟩,
    fun _ _ _ _ e d => g.unique e.2 d.2,?_⟩,fun _ _ _ _ e d => inj (s.1 e.2 d.2),?_⟩
  · funext x y
    apply propext
    constructor
    · exact fun ⟨_,d⟩ => d.1
    · intro e
      have b := edge e
      rw [← g.support] at b
      obtain ⟨a,b⟩ := b
      exact ⟨a,e,b⟩
  · rintro x a y b z ne e d ⟨u,k⟩ ⟨v,l⟩
    exact s.2 ne e.2 d.2 ⟨_,k.2⟩ ⟨_,l.2⟩

abbrev PV := Bool × Fin 3

instance pvAll (p : PV → Prop) [DecidablePred p] : Decidable (∀ x : PV, p x) :=
  decidable_of_iff (∀ b : Bool, ∀ i : Fin 3, p (b,i))
    ⟨fun h x => h x.1 x.2,fun h b i => h (b,i)⟩

def prismEdge (x y : PV) :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)
instance (x y : PV) : Decidable (prismEdge x y) := by unfold prismEdge; infer_instance

theorem pe_symm : ∀ ⦃x y⦄, prismEdge x y → prismEdge y x := by decide

theorem prism_no_five : ¬Colourable prismEdge 5 := by
  rintro ⟨E,g,h⟩
  have ed (x y : PV) (e : prismEdge x y) : ∃ a, E x a y := by
    rw [← g.support] at e
    exact e
  obtain ⟨c,xy⟩ := ed (false,0) (false,1) (by decide)
  obtain ⟨a,yz⟩ := ed (false,1) (false,2) (by decide)
  obtain ⟨b,zx⟩ := ed (false,2) (false,0) (by decide)
  obtain ⟨w,pq⟩ := ed (true,0) (true,1) (by decide)
  obtain ⟨u,qr⟩ := ed (true,1) (true,2) (by decide)
  obtain ⟨v,rp⟩ := ed (true,2) (true,0) (by decide)
  obtain ⟨d,xp⟩ := ed (false,0) (true,0) (by decide)
  obtain ⟨e,yq⟩ := ed (false,1) (true,1) (by decide)
  obtain ⟨f,zr⟩ := ed (false,2) (true,2) (by decide)
  exact prism_impossible h g.rev
    ⟨⟨_,_,_,a,b,c,xy,yz,zx,by decide,by decide,by decide⟩,
     ⟨_,_,_,u,v,w,pq,qr,rp,by decide,by decide,by decide⟩,d,e,f,xp,yq,zr,
     by intro i j hi hj; rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> exact fun h => Bool.false_ne_true (congrArg Prod.fst h)⟩

def sixCol (x y : PV) : Fin 6 := if x.1 = y.1 then
  ⟨(x.2.val+y.2.val)%3,by omega⟩ else ⟨3+x.2.val,by omega⟩

theorem prism_six : Colourable prismEdge 6 := by
  let E := fun x a y => prismEdge x y ∧ sixCol x y = a
  refine ⟨E,⟨?_,fun _ _ _ _ e d => e.2.symm.trans d.2,?_⟩,?_,?_⟩
  · rintro x _ y ⟨h,rfl⟩
    exact ⟨pe_symm h,(show ∀ x y : PV, prismEdge x y → sixCol y x = sixCol x y by decide) x y h⟩
  · funext x y
    simp only [Support,E,exists_and_left,exists_eq',and_true]
  · rintro x a y z ⟨e,rfl⟩ ⟨d,k⟩
    exact (show ∀ x y z : PV, prismEdge x y → prismEdge x z →
      sixCol x z = sixCol x y → y = z by decide +kernel) x y z e d k
  · rintro x a y b z ne ⟨e,rfl⟩ ⟨d,rfl⟩ ⟨u,f,k⟩ ⟨v,g,l⟩
    have g0 : ∀ x y z : PV, prismEdge x y → prismEdge x z →
        sixCol x y ≠ sixCol x z → ∀ u : PV, prismEdge y u → sixCol y u = sixCol x z →
          ∀ v : PV, prismEdge z v → sixCol z v ≠ sixCol x y := by decide +kernel
    exact g0 x y z e d ne u f k v g l

abbrev smallL := node leaf (node leaf leaf)
abbrev smallR := node (node leaf leaf) leaf

def pl : PV → (fan smallL).V ⊕ Unit
  | (false,0) => .inl apex
  | (false,1) => .inl (lhs ())
  | (false,_) => .inr ()
  | (true,0) => .inl (rhs apex)
  | (true,1) => .inl (rhs (lhs ()))
  | (true,_) => .inl (rhs (rhs ()))

def pr : PV → (fan smallR).V ⊕ Unit
  | (false,0) => .inl apex
  | (false,1) => .inl (rhs ())
  | (false,_) => .inr ()
  | (true,0) => .inl (lhs apex)
  | (true,1) => .inl (lhs (rhs ()))
  | (true,_) => .inl (lhs (lhs ()))

def lp : (fan smallL).V ⊕ Unit → PV
  | .inl apex => (false,0)
  | .inl (lhs _) => (false,1)
  | .inr _ => (false,2)
  | .inl (rhs apex) => (true,0)
  | .inl (rhs (lhs _)) => (true,1)
  | .inl (rhs (rhs _)) => (true,2)

def rp : (fan smallR).V ⊕ Unit → PV
  | .inl apex => (false,0)
  | .inl (rhs _) => (false,1)
  | .inr _ => (false,2)
  | .inl (lhs apex) => (true,0)
  | .inl (lhs (rhs _)) => (true,1)
  | .inl (lhs (lhs _)) => (true,2)

theorem both (p : PV → V) (q : V → PV) (pq : Function.LeftInverse q p)
    (qp : Function.LeftInverse p q) (symm : ∀ ⦃x y⦄, A x y → A y x)
    (h : ∀ x y, prismEdge x y ↔ A (p x) (p y)) :
    ¬Colourable A 5 ∧ Colourable A 6 := by
  refine ⟨fun u => prism_no_five (restrict u p pq.injective pe_symm
    (fun _ _ => (h _ _).mp)),restrict prism_six q qp.injective symm ?_⟩
  intro x y e
  rw [h,qp x,qp y]
  exact e

theorem port_ex {P : Port → Prop} : (∃ i, P i) ↔ P root ∨ P first ∨ P last := by
  constructor
  · rintro ⟨(_|_|_),h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h|h|h)
    · exact ⟨root,h⟩
    · exact ⟨first,h⟩
    · exact ⟨last,h⟩

theorem pv_cases (x : PV) : x = (false,0) ∨ x = (false,1) ∨ x = (false,2) ∨
    x = (true,0) ∨ x = (true,1) ∨ x = (true,2) := by revert x; decide

set_option maxHeartbeats 800000 in
theorem small_left : ¬Colourable (Graph smallL) 5 ∧ Colourable (Graph smallL) 6 := by
  apply both pl lp _ _ (graph_symm _)
  · intro x y
    rcases pv_cases x with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases pv_cases y with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Graph,Fan.close,pl,smallL,fan,Fan.fork,Fan.tip,port_ex,prismEdge]
  · intro x
    rcases pv_cases x with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rintro ((_ | ⟨⟩ | (_|⟨⟩|⟨⟩))|⟨⟩) <;> rfl

set_option maxHeartbeats 800000 in
theorem small_right : ¬Colourable (Graph smallR) 5 ∧ Colourable (Graph smallR) 6 := by
  apply both pr rp _ _ (graph_symm _)
  · intro x y
    rcases pv_cases x with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases pv_cases y with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Graph,Fan.close,pr,smallR,fan,Fan.fork,Fan.tip,port_ex,prismEdge]
  · intro x
    rcases pv_cases x with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rintro ((_ | (_|⟨⟩|⟨⟩) | ⟨⟩)|⟨⟩) <;> rfl

end Halin.Whole
#print axioms Halin.Whole.small_left
#print axioms Halin.Whole.small_right
