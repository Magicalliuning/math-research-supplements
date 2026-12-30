import Model
import Triangle

/-!
A plane tree marked at a leaf is specified by the ordered full binary tree
remaining after removal of that leaf. Each internal vertex has two
outgoing children in plane order. A fan consists of this remaining tree
and its leaf path. The three ports, in order, are its root, first and last
leaf. The marked leaf closes the path to a cycle.
-/
namespace Halin.Whole

inductive Port | root | first | last
  deriving DecidableEq, Repr
open Port

inductive Branch (V W : Type)
  | apex
  | lhs (x : V)
  | rhs (y : W)
  deriving DecidableEq
open Branch

structure Fan where
  V : Type
  adj : V → V → Prop
  p : Port → V

def Fan.tip : Fan := ⟨Unit, fun _ _ => False, fun _ => ()⟩

def Fan.fork (l r : Fan) : Fan where
  V := Branch l.V r.V
  adj
    | apex, apex => False
    | apex, lhs x | lhs x, apex => x = l.p root
    | apex, rhs y | rhs y, apex => y = r.p root
    | lhs x, lhs y => l.adj x y
    | rhs x, rhs y => r.adj x y
    | lhs x, rhs y | rhs y, lhs x => x = l.p last ∧ y = r.p first
  p
    | root => apex
    | first => lhs (l.p first)
    | last => rhs (r.p last)

def fan : Tree → Fan
  | .leaf => .tip
  | .node l r => (fan l).fork (fan r)

def Fan.close (s : Fan) : s.V ⊕ Unit → s.V ⊕ Unit → Prop
  | .inl x, .inl y => s.adj x y
  | .inl x, .inr _ | .inr _, .inl x => ∃ i, s.p i = x
  | .inr _, .inr _ => False

abbrev Graph (t : Tree) := (fan t).close

theorem ports {t : Tree} (h : t ≠ .leaf) : Function.Injective (fan t).p := by
  cases t with
  | leaf => contradiction
  | node l r =>
    rintro (_|_|_) (_|_|_) eq <;> first | rfl | cases eq

theorem fan_symm (t : Tree) : ∀ ⦃x y⦄, (fan t).adj x y → (fan t).adj y x := by
  induction t with
  | leaf => exact fun _ _ h => h
  | node l r hl hr =>
    rintro (_|x|x) (_|y|y) h <;> first | exact h | exact hl h | exact hr h

theorem fan_ir (t : Tree) : ∀ x, ¬(fan t).adj x x := by
  induction t with
  | leaf => exact fun _ h => h
  | node l r hl hr =>
    rintro (_|x|x)
    · exact fun h => h
    · exact hl x
    · exact hr x

theorem graph_ir (t : Tree) : ∀ x, ¬Graph t x x := by
  rintro (x|x)
  · exact fan_ir t x
  · exact fun h => h

theorem graph_symm (t : Tree) : ∀ ⦃x y⦄, Graph t x y → Graph t y x := by
  rintro (x|x) (y|y) h <;> first | exact h | exact fan_symm t h

variable {V W K : Type}

def Fan.inc (s : Fan) (x : s.V) : s.V ⊕ Port → Prop
  | .inl y => s.adj x y
  | .inr i => s.p i = x

def Triple (a : V → Prop) :=
  ∃ x y z, a x ∧ a y ∧ a z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  ∀ w, a w → w = x ∨ w = y ∨ w = z

theorem Triple.map {a : V → Prop} {b : W → Prop} (h : Triple a) (f : V → W)
    (send : ∀ x, a x → b (f x)) (onto : ∀ y, b y → ∃ x, a x ∧ f x = y)
    (inj : ∀ x y, a x → a y → f x = f y → x = y) : Triple b := by
  obtain ⟨x,y,z,hx,hy,hz,n,m,k,all⟩ := h
  refine ⟨f x,f y,f z,send _ hx,send _ hy,send _ hz,mt (inj _ _ hx hy) n,
    mt (inj _ _ hx hz) m,mt (inj _ _ hy hz) k,?_⟩
  intro w hw
  obtain ⟨t,d,rfl⟩ := onto _ hw
  rcases all t d with rfl|rfl|rfl <;> simp

def leftInc (l r : Fan) : l.V ⊕ Port → (l.fork r).V ⊕ Port
  | .inl y => .inl (lhs y)
  | .inr .root => .inl apex
  | .inr .first => .inr .first
  | .inr .last => .inl (rhs (r.p first))

def rightInc (l r : Fan) : r.V ⊕ Port → (l.fork r).V ⊕ Port
  | .inl y => .inl (rhs y)
  | .inr .root => .inl apex
  | .inr .first => .inl (lhs (l.p last))
  | .inr .last => .inr .last

theorem left_three (l r : Fan) (x : l.V) (h : Triple (l.inc x)) :
    Triple ((l.fork r).inc (lhs x)) := by
  apply h.map (leftInc l r)
  · rintro (y|(_|_|_)) e
    · exact e
    · exact Eq.symm e
    · exact congrArg lhs e
    · exact ⟨Eq.symm e,rfl⟩
  · rintro ((_ | y | y)|(_|_|_)) e
    · exact ⟨.inr root,Eq.symm e,rfl⟩
    · exact ⟨.inl y,e,rfl⟩
    · obtain ⟨a,rfl⟩ := e
      exact ⟨.inr last,a.symm,rfl⟩
    · cases e
    · exact ⟨.inr first,Branch.lhs.inj e,rfl⟩
    · cases e
  · rintro (u|(_|_|_)) (v|(_|_|_)) _ _ e <;> cases e <;> rfl

theorem right_three (l r : Fan) (x : r.V) (h : Triple (r.inc x)) :
    Triple ((l.fork r).inc (rhs x)) := by
  apply h.map (rightInc l r)
  · rintro (y|(_|_|_)) e
    · exact e
    · exact Eq.symm e
    · exact ⟨rfl,Eq.symm e⟩
    · exact congrArg rhs e
  · rintro ((_ | y | y)|(_|_|_)) e
    · exact ⟨.inr root,Eq.symm e,rfl⟩
    · obtain ⟨rfl,a⟩ := e
      exact ⟨.inr first,a.symm,rfl⟩
    · exact ⟨.inl y,e,rfl⟩
    · cases e
    · cases e
    · exact ⟨.inr last,Branch.rhs.inj e,rfl⟩
  · rintro (u|(_|_|_)) (v|(_|_|_)) _ _ e <;> cases e <;> rfl

theorem three (t : Tree) : ∀ x, Triple ((fan t).inc x) := by
  induction t with
  | leaf =>
    rintro ⟨⟩
    refine ⟨.inr root,.inr first,.inr last,rfl,rfl,rfl,(by intro e; cases e),
      (by intro e; cases e),(by intro e; cases e),?_⟩
    rintro (y|(_|_|_)) h <;> cases h
    all_goals simp
  | node l r hl hr =>
    rintro (_|x|x)
    · refine ⟨.inl (lhs ((fan l).p root)),.inl (rhs ((fan r).p root)),
        .inr root,rfl,rfl,rfl,(by intro e; cases e),(by intro e; cases e),
        (by intro e; cases e),?_⟩
      rintro ((_ | y | y)|(_|_|_)) e
      · cases e
      · exact .inl (congrArg (fun z => Sum.inl (lhs z)) e)
      · exact .inr (.inl (congrArg (fun z => Sum.inl (rhs z)) e))
      · exact .inr (.inr rfl)
      · cases e
      · cases e
    · exact left_three _ _ x (hl x)
    · exact right_three _ _ x (hr x)

theorem cubic {t : Tree} (h : t ≠ .leaf) : ∀ x, Triple (Graph t x) := by
  have p := ports h
  rintro (x|⟨⟩)
  · apply (three t x).map (Sum.map id (fun _ => ()))
    · rintro (y|i) g
      · exact g
      · exact ⟨i,g⟩
    · rintro (y|⟨⟩) g
      · exact ⟨.inl y,g,rfl⟩
      · obtain ⟨i,d⟩ := g
        exact ⟨.inr i,d,rfl⟩
    · rintro (u|i) (v|j) a b e
      · exact congrArg Sum.inl (Sum.inl.inj e)
      · cases e
      · cases e
      · exact congrArg Sum.inr (p (Eq.trans a (Eq.symm b)))
  · refine ⟨.inl ((fan t).p root),.inl ((fan t).p first),.inl ((fan t).p last),
      ⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,?_,?_,?_,?_⟩
    · exact fun e => (by decide : root ≠ first) (p (Sum.inl.inj e))
    · exact fun e => (by decide : root ≠ last) (p (Sum.inl.inj e))
    · exact fun e => (by decide : first ≠ last) (p (Sum.inl.inj e))
    · rintro (y|⟨⟩) hy
      · obtain ⟨(_|_|_),rfl⟩ := hy <;> simp
      · cases hy

theorem fan_triangle (t : Tree) (h : t ≠ .leaf) : Triangle (fan t).adj := by
  induction t with
  | leaf => contradiction
  | node l r hl hr =>
    by_cases a : l = .leaf
    · by_cases b : r = .leaf
      · subst l r
        exact ⟨apex,lhs (),rhs (),rfl,rfl,⟨rfl,rfl⟩,(by intro e; cases e),(by intro e; cases e),(by intro e; cases e)⟩
      · obtain ⟨x,y,z,q,w,e,n,m,k⟩ := hr b
        exact ⟨rhs x,rhs y,rhs z,q,w,e,mt Branch.rhs.inj n,mt Branch.rhs.inj m,mt Branch.rhs.inj k⟩
    · obtain ⟨x,y,z,q,w,e,n,m,k⟩ := hl a
      exact ⟨lhs x,lhs y,lhs z,q,w,e,mt Branch.lhs.inj n,mt Branch.lhs.inj m,mt Branch.lhs.inj k⟩

theorem graph_triangle {t : Tree} (h : t ≠ .leaf) : Triangle (Graph t) := by
  obtain ⟨x,y,z,q,w,e,n,m,k⟩ := fan_triangle t h
  exact ⟨.inl x,.inl y,.inl z,q,w,e,mt Sum.inl.inj n,mt Sum.inl.inj m,mt Sum.inl.inj k⟩

theorem graph_rich {t : Tree} (h : t ≠ .leaf) : Rich (Graph t) := by
  intro x y z
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,_⟩ := cubic h x
  by_cases ay : a = y
  · subst y
    by_cases bz : b = z
    · subst z
      exact ⟨c,hc,ac.symm,bc.symm⟩
    exact ⟨b,hb,ab.symm,bz⟩
  by_cases az : a = z
  · subst z
    by_cases by' : b = y
    · subst y
      exact ⟨c,hc,bc.symm,ac.symm⟩
    exact ⟨b,hb,by',ab.symm⟩
  exact ⟨a,ha,ay,az⟩

structure Labelling (A : V → V → Prop) (E : V → K → V → Prop) : Prop where
  rev : ∀ ⦃x a y⦄, E x a y → E y a x
  unique : ∀ ⦃x a b y⦄, E x a y → E x b y → a = b
  support : Support E = A

def Colourable (A : V → V → Prop) (q : Nat) :=
  ∃ E : V → Fin q → V → Prop, Labelling A E ∧ Star E

theorem colourable_iff {A : V → V → Prop} (ir : ∀ x, ¬ A x x) (q : Nat) :
    Colourable A q ↔ ∃ E : V → Fin q → V → Prop,
      Labelling A E ∧ Proper E ∧ PathSquare E := by
  apply exists_congr
  intro E
  have h (g : Labelling A E) : Star E ↔ Proper E ∧ PathSquare E := by
    apply path_square_iff g.rev _ g.unique
    rintro x a y e rfl
    apply ir x
    rw [← g.support]
    exact ⟨_,e⟩
  exact ⟨fun d => ⟨d.1,(h d.1).mp d.2⟩,fun d => ⟨d.1,(h d.1).mpr d.2⟩⟩

theorem four_impossible {t : Tree} (h : t ≠ .leaf) : ¬Colourable (Graph t) 4 := by
  rintro ⟨E,g,s⟩
  exact triangle_no_four g.rev (g.support.symm ▸ graph_rich h) (g.support.symm ▸ graph_triangle h) s

end Halin.Whole
#print axioms Halin.Whole.four_impossible
#print axioms Halin.Whole.colourable_iff
#print axioms Halin.Whole.cubic
