import Plane
/-!
A certificate for an open fan records three edge colours and upper
bounds on one-step and two-step alternating continuations. Entries for
ports at distinct vertices may have equal colours.
-/
namespace Halin.Whole
open Port

structure Row where
  mark : C
  near : C → Bool
  far : C → Bool

abbrev Profile := Port → Row
def label (w : Profile) (i : Port) := (w i).mark

def triple {α : Type} (a b d : α) : Port → α
  | root => a
  | first => b
  | last => d

variable {V W : Type}
abbrev Part (V : Type) := Side V Port C

structure OpenOK (s : Part V) (c : Port → C) : Prop extends Ready s c where
  properPins : ∀ ⦃i j⦄, s.p i = s.p j → c i = c j → i = j

structure Bound (s : Part V) (w : Profile) : Prop extends OpenOK s (label w) where
  near : ∀ i a, a ≠ label w i → s.has (label w) (s.p i) a → (w i).near a
  far : ∀ i a, Long s (label w) i a → (w i).far a

structure OnFan (g : Fan) (s : Part g.V) : Prop extends Labelling g.adj s.arc where
  pins : s.p = g.p

def Offers (g : Fan) (w : Profile) := ∃ s : Part g.V, OnFan g s ∧ Bound s w

def leafRow (i j k : C) : Row := ⟨i,fun a => decide (a = j ∨ a = k),fun _ => false⟩
def seed : Profile := triple (leafRow 0 1 2) (leafRow 1 0 2) (leafRow 2 0 1)
def unitPart : Part Unit := ⟨fun _ _ _ => False,fun h => h,fun _ => ()⟩

theorem seed_ok : Offers Fan.tip seed := by
  refine ⟨unitPart,⟨⟨fun _ _ _ h => unitPart.rev h,?_,?_⟩,rfl⟩,⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_⟩⟩
  · intro x a b y e; cases e
  · funext x y; exact propext ⟨fun ⟨_,e⟩ => e,fun e => e.elim⟩
  · intro x a y z e; cases e
  · intro i y e; cases e
  · intro x a y b z h e; cases e
  · rintro (_|_|_) (_|_|_) _ h <;> first | rfl | revert h; decide
  · rintro (_|_|_) a ne (⟨_,e⟩|⟨(_|_|_),_,rfl⟩) <;> first | cases e | exact (ne rfl).elim | decide
  · rintro i a ⟨_,h,_⟩; cases h

/-- A checked substitution needs only a left inverse. -/
structure Relab where
  toC : C → C
  fromC : C → C

def Relab.Valid (e : Relab) := ∀ a, e.fromC (e.toC a) = a

def Relab.act (e : Relab) (w : Profile) : Profile := fun i =>
  ⟨e.toC (label w i),(w i).near ∘ e.fromC,(w i).far ∘ e.fromC⟩

def remap (s : Part V) (e : Relab) : Part V where
  p := s.p
  arc x a y := ∃ b, s.arc x b y ∧ e.toC b = a
  rev := by
    rintro x a y ⟨b,h,rfl⟩
    exact ⟨b,s.rev h,rfl⟩

theorem relabel {g : Fan} {w : Profile} (h : Offers g w) {e : Relab} (v : e.Valid) :
    Offers g (e.act w) := by
  obtain ⟨s,a,b⟩ := h
  have inj : Function.Injective e.toC := Function.LeftInverse.injective v
  have back {x d} (z : (remap s e).has (label (e.act w)) x (e.toC d)) :
      s.has (label w) x d := by
    rcases z with ⟨y,k,f,t⟩ | ⟨i,k,t⟩
    · rw [inj t] at f
      exact .inl ⟨_,f⟩
    · exact .inr ⟨i,k,inj t⟩
  refine ⟨remap s e,⟨⟨fun _ _ _ h => (remap s e).rev h,?_,?_⟩,a.pins⟩,⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_⟩⟩
  · rintro x c d y ⟨u,f,rfl⟩ ⟨z,k,rfl⟩
    exact congrArg e.toC (a.unique f k)
  · rw [← a.support]
    funext x y
    apply propext
    exact ⟨fun ⟨_,u,f,_⟩ => ⟨u,f⟩,fun ⟨u,f⟩ => ⟨_,u,f,rfl⟩⟩
  · rintro x c y z ⟨u,f,rfl⟩ ⟨t,k,d⟩
    rw [inj d] at k
    exact b.proper f k
  · rintro i y ⟨u,f,d⟩
    have z : u = label w i := inj d
    rw [z] at f
    exact b.free _ _ f
  · rintro x c y d z n ⟨u,f,rfl⟩ ⟨t,k,rfl⟩ l r
    exact b.guard (mt (congrArg e.toC) n) f k (back l) (back r)
  · exact fun _ _ u d => b.properPins u (inj d)
  · rintro i k ne z
    obtain ⟨d,rfl⟩ : ∃ d, e.toC d = k := by
      rcases z with ⟨_,d,_,rfl⟩|⟨j,_,rfl⟩
      · exact ⟨_,rfl⟩
      · exact ⟨label w j,rfl⟩
    change (w i).near (e.fromC (e.toC d)) = true
    rw [v d]
    exact b.near _ _ (mt (congrArg e.toC) ne) (back z)
  · rintro i k ⟨y,⟨d,f,rfl⟩,z⟩
    change (w i).far (e.fromC (e.toC d)) = true
    rw [v d]
    exact b.far _ _ ⟨y,f,back (d:=label w i) z⟩

/-- Test at a newly inserted degree-three vertex. -/
def PairOK (x y : Row) : Prop :=
  x.mark ≠ y.mark ∧ x.far y.mark ≠ true ∧ y.far x.mark ≠ true ∧
  (x.near y.mark = true → y.near x.mark ≠ true)

instance (x y : Row) : Decidable (PairOK x y) := by unfold PairOK; infer_instance

def CanClose (w : Profile) :=
  PairOK (w root) (w first) ∧ PairOK (w first) (w last) ∧ PairOK (w last) (w root)

instance (w : Profile) : Decidable (CanClose w) := by unfold CanClose; infer_instance

theorem pair_flip {a b} (h : PairOK a b) : PairOK b a :=
  ⟨h.1.symm,h.2.2.1,h.2.1,fun v u => h.2.2.2 u v⟩

theorem pairs {w : Profile} (h : CanClose w) (i j) (n : i ≠ j) :
    PairOK (w i) (w j) := by
  rcases h with ⟨a,b,c⟩
  cases i <;> cases j <;> first | exact (n rfl).elim | exact a | exact b | exact c | exact pair_flip a | exact pair_flip b | exact pair_flip c

theorem close_ok {t : Tree} (ht : t ≠ .leaf) {w : Profile} (h : Offers (fan t) w)
    (k : CanClose w) : Colourable (Graph t) 5 := by
  obtain ⟨s,a,b⟩ := h
  have inj : Function.Injective (label w) := by
    intro i j v
    by_contra n
    exact (pairs k i j n).1 v
  have pin : Function.Injective s.p := a.pins.symm ▸ ports ht
  refine ⟨Join s unitPart (label w),⟨?_,?_,?_⟩,(cut_iff _ _ _ inj).mpr ?_⟩
  · rintro (x|x) d (y|y) e
    · exact s.rev e
    · obtain ⟨i,q,w,z⟩ := e
      exact ⟨i,z,w,q⟩
    · obtain ⟨i,q,w,z⟩ := e
      exact ⟨i,z,w,q⟩
    · cases e
  · rintro (x|x) d f (y|y) e l
    · exact a.unique e l
    · obtain ⟨i,q,rfl,_⟩ := e
      obtain ⟨j,z,rfl,_⟩ := l
      exact congrArg _ (pin (q.trans z.symm))
    · obtain ⟨i,_,rfl,q⟩ := e
      obtain ⟨j,_,rfl,z⟩ := l
      exact congrArg _ (pin (q.trans z.symm))
    · cases e
  · funext x y
    apply propext
    cases x <;> cases y
    · exact Iff.of_eq (congrFun (congrFun a.support _) _)
    · constructor
      · rintro ⟨_,i,q,_,_⟩
        exact ⟨i,by rw [← a.pins]; exact q⟩
      · rintro ⟨i,q⟩
        exact ⟨_,i,by rw [a.pins]; exact q,rfl,rfl⟩
    · constructor
      · rintro ⟨_,i,_,_,q⟩
        exact ⟨i,by rw [← a.pins]; exact q⟩
      · rintro ⟨i,q⟩
        exact ⟨_,i,rfl,rfl,by rw [a.pins]; exact q⟩
    · exact ⟨fun ⟨_,e⟩ => e,fun e => False.elim e⟩
  · refine ⟨b.toReady,⟨?_,?_,?_⟩,?_,?_,separated pin _ _,?_⟩
    · intro x d y z e; cases e
    · intro i y e; cases e
    · intro x d y f z n e; cases e
    · rintro i d n l (⟨_,e⟩|⟨j,_,rfl⟩)
      · cases e
      · exact (pairs k i j (mt (congrArg (label w)) n)).2.1 (b.far _ _ l)
    · rintro i d n ⟨_,e,_⟩; cases e
    · intro i j n _ u v
      exact (pairs k i j (mt (congrArg (label w)) n)).2.2.2
        (b.near i _ n.symm u) (b.near j _ n v)

end Halin.Whole
#print axioms Halin.Whole.close_ok
#print axioms Halin.Whole.relabel
