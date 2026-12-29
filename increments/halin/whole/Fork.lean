import Profile
namespace Halin.Whole
open Port Branch

variable {V W : Type}

def forkPart (s : Part V) (t : Part W) (a b c : C) : Part (Branch V W) where
  p := triple apex (lhs (s.p first)) (rhs (t.p last))
  arc
    | apex, _, apex => False
    | apex, k, lhs x | lhs x, k, apex => x = s.p root ∧ k = a
    | apex, k, rhs y | rhs y, k, apex => y = t.p root ∧ k = b
    | lhs x, k, lhs y => s.arc x k y
    | rhs x, k, rhs y => t.arc x k y
    | lhs x, k, rhs y | rhs y, k, lhs x => x = s.p last ∧ y = t.p first ∧ k = c
  rev := by
    rintro (_|x|x) k (_|y|y) h <;> first | exact h | exact s.rev h | exact t.rev h

theorem on_fork {l r : Fan} {s : Part l.V} {t : Part r.V}
    (u : OnFan l s) (v : OnFan r t) (a b c : C) :
    OnFan (l.fork r) (forkPart s t a b c) := by
  refine ⟨⟨fun _ _ _ e => (forkPart s t a b c).rev e,?_,?_⟩,?_⟩
  · rintro (_|x|x) i j (_|y|y) e d
    · cases e
    · exact e.2.trans d.2.symm
    · exact e.2.trans d.2.symm
    · exact e.2.trans d.2.symm
    · exact u.unique e d
    · exact e.2.2.trans d.2.2.symm
    · exact e.2.trans d.2.symm
    · exact e.2.2.trans d.2.2.symm
    · exact v.unique e d
  · funext x y
    have le (x y : l.V) : (∃ i, s.arc x i y) = l.adj x y :=
      congrFun (congrFun u.support x) y
    have re (x y : r.V) : (∃ i, t.arc x i y) = r.adj x y :=
      congrFun (congrFun v.support x) y
    cases x <;> cases y <;>
      simp [Support,forkPart,Fan.fork,u.pins,v.pins,le,re]
  · funext i
    cases i <;> simp [forkPart,Fan.fork,triple,u.pins,v.pins]

abbrev mergePart (s : Part V) (t : Part W) (l r : Profile) :=
  forkPart s t (label l root) (label r root) (label l last)

def RootHas (a b u d : C) := d = a ∨ d = b ∨ d = u

theorem top_seen {s : Part V} {t : Part W} {l r w : Profile} {d : C}
    (h : (mergePart s t l r).has (label w) apex d) :
    RootHas (label l root) (label r root) (label w root) d := by
  rcases h with ⟨(_|x|y),g⟩ | ⟨(_|_|_),q,e⟩
  · cases g
  · exact .inl g.2
  · exact .inr (.inl g.2)
  · exact .inr (.inr e.symm)
  · cases q
  · cases q

theorem left_seen {s : Part V} {t : Part W} {l r w : Profile} {x d}
    (eq : label l first = label w first)
    (h : (mergePart s t l r).has (label w) (lhs x) d) :
    s.has (label l) x d := by
  rcases h with ⟨(_|u|y),g⟩ | ⟨(_|_|_),q,e⟩
  · exact .inr ⟨root,g.1.symm,g.2.symm⟩
  · exact .inl ⟨u,g⟩
  · exact .inr ⟨last,g.1.symm,g.2.2.symm⟩
  · cases q
  · exact .inr ⟨first,Branch.lhs.inj q,eq.trans e⟩
  · cases q

theorem right_seen {s : Part V} {t : Part W} {l r w : Profile} {x d}
    (eq : label r last = label w last) (link : label l last = label r first)
    (h : (mergePart s t l r).has (label w) (rhs x) d) :
    t.has (label r) x d := by
  rcases h with ⟨(_|u|y),g⟩ | ⟨(_|_|_),q,e⟩
  · exact .inr ⟨root,g.1.symm,g.2.symm⟩
  · exact .inr ⟨first,g.2.1.symm,link.symm.trans g.2.2.symm⟩
  · exact .inl ⟨y,g⟩
  · cases q
  · cases q
  · exact .inr ⟨last,Branch.rhs.inj q,eq.trans e⟩

/-- One child of a fork. Its root and one extreme will be attached.
The other extreme is inherited by the parent. -/
def Arm (tip : Bool) (o x y b z u w : Row) : Prop :=
  x.mark = w.mark ∧
  o.far b.mark ≠ true ∧ o.far u.mark ≠ true ∧
  (∀ d : C, y.far d = true → z.near d ≠ true) ∧
  (∀ d : C, x.near d = true → w.near d = true) ∧
  (∀ d : C, x.far d = true → w.far d = true) ∧
  (tip = true →
     ((y.mark = b.mark ∨ y.mark = u.mark) → z.near o.mark ≠ true) ∧
     ((x.mark = b.mark ∨ x.mark = u.mark) → w.far o.mark = true) ∧
     (z.near x.mark = true → w.far y.mark = true))

instance (tip : Bool) (o x y b z u w : Row) : Decidable (Arm tip o x y b z u w) := by
  unfold Arm; infer_instance

def Step (tl tr : Bool) (l r w : Profile) : Prop :=
  label l last = label r first ∧
  label l root ≠ label r root ∧ label l root ≠ label w root ∧ label r root ≠ label w root ∧
  (w root).near (label l root) = true ∧ (w root).near (label r root) = true ∧
  ((l root).near (label w root) = true → (w root).far (label l root) = true) ∧
  ((r root).near (label w root) = true → (w root).far (label r root) = true) ∧
  ((l root).near (label r root) = true → (r root).near (label l root) ≠ true) ∧
  Arm tl (l root) (l first) (l last) (r root) (r first) (w root) (w first) ∧
  Arm tr (r root) (r last) (r first) (l root) (l last) (w root) (w last)

instance (tl tr : Bool) (l r w : Profile) : Decidable (Step tl tr l r w) := by
  unfold Step; infer_instance

def IsTip (t : Tree) : Bool :=
  match t with
  | .leaf => true
  | .node _ _ => false

def Apart (s : Part V) (tip : Bool) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → s.p i = s.p j → tip = true

theorem apart {t : Tree} {s} (h : OnFan (fan t) s) : Apart s (IsTip t) := by
  intro i j n d
  rw [h.pins] at d
  by_cases ht : t = .leaf
  · rw [ht]; rfl
  · exact (n (ports ht d)).elim

end Halin.Whole
