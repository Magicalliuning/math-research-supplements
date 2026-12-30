import Seam
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

namespace Halin
abbrev I := Fin 3
abbrev C := Fin 5
abbrev Edge := Nat × Nat
abbrev Paint := Edge → C
abbrev Piece := Side Nat I C
abbrev Perm := Equiv.Perm C
def base (i : I) : C := ⟨i.val, by omega⟩
theorem base_inj : Function.Injective base := fun _ _ h => Fin.ext (congrArg (fun a : C => a.val) h)
abbrev ids : List I := [0,1,2]
theorem mem_ids (i : I) : i ∈ ids := by revert i; decide
def key (x y : Nat) : Edge := (min x y, max x y)

inductive Tree
| leaf
| node (l r : Tree)
deriving DecidableEq, Repr

namespace Tree
def size : Tree → Nat
  | leaf => 1
  | node l r => l.size + r.size
def reflect : Tree → Tree
  | leaf => leaf
  | node l r => node r.reflect l.reflect
def first : Tree → Nat → Nat
  | leaf, v => v
  | node l _, v => l.first (2*v+1)
def last : Tree → Nat → Nat
  | leaf, v => v
  | node _ r, v => r.last (2*v+2)

/-- Heap numbering. Include the bridge from the last leaf on the left to
the first on the right at precisely their least common ancestor. -/
def edges : Tree → Nat → List Edge
  | leaf, _ => []
  | node l r, v =>
    let x := 2*v+1
    let y := 2*v+2
    (v,x) :: (v,y) :: (l.last x, r.first y) :: (l.edges x ++ r.edges y)

def darts (t : Tree) := t.edges 0 ++ (t.edges 0).map Prod.swap
def ports (t : Tree) (outer : Bool) (i : I) : Nat :=
  if i = 0 then 0 else if (i = 1) = (outer = false) then t.first 0 else t.last 0

def side (t : Tree) (outer : Bool) (f : Paint) : Piece where
  arc x a y := (x,y) ∈ t.darts ∧ f (key x y) = a
  rev := by
    rintro x a y ⟨h,e⟩
    refine ⟨?_,by simpa [key, min_comm, max_comm] using e⟩
    simp only [darts, List.mem_append, List.mem_map] at *
    rcases h with h | ⟨⟨i,j⟩,h,d⟩
    · exact .inr ⟨_,h,rfl⟩
    · cases d
      exact .inl h
  p := t.ports outer

abbrev inside (t : Tree) (f : Paint) := t.side false f
abbrev outside (t : Tree) (f : Paint) := t.side true f

theorem edge {t : Tree} {x y : Nat} (f : Paint) (h : (x,y) ∈ t.edges 0) :
    (t.inside f).arc x (f (key x y)) y :=
  ⟨List.mem_append_left _ h,rfl⟩

theorem positive (t : Tree) : 1 ≤ t.size := by
  induction t with
  | leaf => exact Nat.le_refl _
  | node l r il ir => simp only [size]; omega
end Tree

/-- The distinguished old leaf. In the complement its parent is the root.
The old predecessor is the last leaf, the successor the first. -/
def cap : Side Unit I C := ⟨fun _ _ _ => False, fun h => h, fun _ => ()⟩

/-- Rooting the plane tree at the neighbour of the marked leaf, with the
leaf as incoming edge, leaves a nontrivial ordered full binary tree. -/
structure Input where
  tree : Tree
  nontrivial : tree ≠ .leaf
  f : Paint
  c : I → C
  inj : Function.Injective c
  valid : Star (Join (tree.outside f) cap c)

abbrev Input.ext (e : Input) := e.tree.outside e.f
def Works (t : Tree) (f : Paint) (e : Input) :=
  Star (Join e.ext (t.inside f) e.c)

def Adaptive (t : Tree) := ∀ e : Input, ∃ f, Works t f e
def Internal (t : Tree) (f : Paint) :=
  ∀ e : Input, ∃ σ : Perm, Works t (σ ∘ f) e
def Use (t : Tree) (f : Paint) (u : I → C) (e : Input) :=
  ∃ σ : Perm, σ ∘ u = e.c ∧ Works t (σ ∘ f) e
def Fixed (t : Tree) (f : Paint) (u : I → C) := ∀ e, Use t f u e
def One (t : Tree) := ∃ f u, Fixed t f u
def Inner (t : Tree) := ∃ f, Internal t f
theorem One.inner {t} : One t → Inner t := by
  rintro ⟨f,u,h⟩
  refine ⟨f,fun e => ?_⟩
  obtain ⟨σ,_,w⟩ := h e
  exact ⟨σ,w⟩
theorem Inner.adaptive {t} : Inner t → Adaptive t := by
  rintro ⟨f,h⟩ e
  obtain ⟨σ,w⟩ := h e
  exact ⟨_,w⟩


theorem align (c : I → C) (hc : Function.Injective c) :
    ∃ σ : Perm, σ ∘ base = c := by
  let a : Perm := Equiv.swap (base 0) (c 0)
  have h0 : a (base 0) = c 0 := Equiv.swap_apply_left ..
  let b := a.trans (Equiv.swap (a (base 1)) (c 1))
  have h1 : b (base 1) = c 1 := Equiv.swap_apply_left ..
  have b0 : b (base 0) = c 0 := by
    change Equiv.swap _ _ (a (base 0)) = _
    rw [Equiv.swap_apply_of_ne_of_ne (a.injective.ne (base_inj.ne (by decide : (0:I) ≠ 1)))
      (h0 ▸ hc.ne (by decide : (0:I) ≠ 1) : a (base 0) ≠ c 1)]
    exact h0
  refine ⟨b.trans (Equiv.swap (b (base 2)) (c 2)),?_⟩
  funext i
  have aux (j : I) (hj : j ≠ 2) (eq : b (base j) = c j) :
      Equiv.swap (b (base 2)) (c 2) (b (base j)) = c j := by
    rw [Equiv.swap_apply_of_ne_of_ne (b.injective.ne (base_inj.ne hj))
      (by rw [eq]; exact hc.ne hj), eq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide) with rfl|rfl|rfl
  · exact aux 0 (by decide) b0
  · exact aux 1 (by decide) h1
  · exact Equiv.swap_apply_left ..

theorem capSeen (c : I → C) (i : I) : cap.has c () (c i) :=
  .inr ⟨i,rfl,rfl⟩

theorem Input.split (e : Input) :
    Ready e.ext e.c ∧ Function.Injective e.ext.p ∧
    (∀ i j, i ≠ j → ¬ Long e.ext e.c i (e.c j)) ∧
    (∀ i j, i ≠ j → e.ext.has e.c (e.ext.p i) (e.c j) →
      e.ext.has e.c (e.ext.p j) (e.c i) → False) := by
  obtain ⟨r,_,f,_,m,n⟩ := (cut_iff _ _ _ e.inj).mp e.valid
  refine ⟨r,?_,?_,fun i j h => n i j (e.inj.ne h) rfl⟩
  · intro i j eq
    by_contra h
    exact m i j (e.inj.ne h) eq (capSeen e.c j) (capSeen e.c i)
  · exact fun i j h d => f i _ (e.inj.ne h) d (capSeen e.c j)

def Primary (a : C) := ∃ i, base i = a
theorem primary_iff (a : C) : Primary a ↔ a.val < 3 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact i.isLt
  · intro h
    exact ⟨⟨_,h⟩,rfl⟩

/-- In the optional exceptional ordered pair the inside continuation
may use two steps, but then the outside must stop immediately. -/
structure Profile (p : Piece) (allow : I → I → Prop) : Prop where
  ready : Ready p base
  sep : Function.Injective p.p
  main : ∀ i b, p.has base (p.p i) b → Primary b
  short : ∀ i j, i ≠ j → Long p base i (base j) → allow i j

def Strict (p : Piece) := Profile p (fun _ _ => False)

theorem transfer {t : Tree} {f : Paint} {allow : I → I → Prop}
    (h : Profile (t.inside f) allow) (e : Input) (σ : Perm) (eq : σ ∘ base = e.c)
    (stop : ∀ i j, allow i j → ¬e.ext.has e.c (e.ext.p i) (e.c j)) :
    Works t (σ ∘ f) e := by
  have col (i : I) : σ (base i) = e.c i := congrFun eq i
  let p := t.inside f
  let q := t.inside (σ ∘ f)
  have arc {x a y} (z : q.arc x (σ a) y) : p.arc x a y :=
    ⟨z.1,σ.injective z.2⟩
  have has {x a} (z : q.has e.c x (σ a)) : p.has base x a := by
    rcases z with ⟨y,h'⟩ | ⟨i,u,v⟩
    · exact .inl ⟨y,arc h'⟩
    · exact .inr ⟨i,u,σ.injective ((col i).trans v)⟩
  obtain ⟨r,s,short,_⟩ := e.split
  apply (cut_iff _ _ _ e.inj).mpr
  refine ⟨r,⟨?_,?_,?_⟩,?_,?_,separated s _ _,separated h.sep _ _⟩
  · intro x a y z ey ez
    obtain ⟨a,rfl⟩ := σ.surjective a
    exact h.ready.proper (arc ey) (arc ez)
  · intro i y d
    rw [← col] at d
    exact h.ready.free i y (arc d)
  · intro x a y b z ne d u v w
    obtain ⟨a,rfl⟩ := σ.surjective a
    obtain ⟨b,rfl⟩ := σ.surjective b
    exact h.ready.guard (mt (congrArg σ) ne) (arc d) (arc u) (has v) (has w)
  · intro i b ne l z
    obtain ⟨b,rfl⟩ := σ.surjective b
    obtain ⟨j,rfl⟩ := h.main i _ (has z)
    rw [col] at ne l
    exact short i j (mt (congrArg e.c) ne) l
  · rintro i b ne ⟨y,d,w⟩ z
    obtain ⟨b,rfl⟩ := σ.surjective b
    obtain ⟨j,rfl⟩ := h.main i _ (.inl ⟨y,arc d⟩)
    rw [col] at ne z
    rw [← col] at w
    exact stop i j (h.short i j (mt (congrArg e.c) ne) ⟨y,arc d,has w⟩) z

theorem strict_fixed {t : Tree} {f : Paint} (h : Strict (t.inside f)) :
    Fixed t f base := by
  intro e
  obtain ⟨σ,eq⟩ := align _ e.inj
  exact ⟨σ,eq,transfer h e σ eq (fun _ _ d => d.elim)⟩

end Halin
#print axioms Halin.strict_fixed
