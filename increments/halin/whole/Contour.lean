import Order
import Mathlib.Tactic.Tauto

/-!
An alternative definition using only lists of the original vertex names,
parent-child edges and an independent outer cycle. No open fans, colour
profiles or gluing rules occur in the definition of ByContour.
-/
namespace Halin.Whole
namespace Contour
open Branch Port
variable {V U W : Type}

/-- A plane tree traversed from the neighbour of a marked leaf.
Arguments are the current root, all vertices in preorder, leaves in
plane order and the directed parent-child edges. -/
inductive Trace {V : Type} : V → List V → List V → List (V × V) → Prop
  | single (x : V) : Trace x [x] [x] []
  | fork (z : V) {x y : V} {xs ys l r a b} :
      Trace x xs l a → Trace y ys r b →
      Trace z (z :: (xs ++ ys)) (l ++ r) ((z,x) :: (z,y) :: (a ++ b))

def TreeEdge (es : List (V × V)) (x y : V) :=
  (x,y) ∈ es ∨ (y,x) ∈ es

def Next (x y : V) : List V → Prop
  | [] => False
  | z::zs => (z = x ∧ zs.head? = some y) ∨ Next x y zs

def PathEdge (ls : List V) (x y : V) := Next x y ls ∨ Next y x ls

/-- The characteristic tree and the outer cycle are formed separately.
The distinguished leaf is m. Its neighbour r must branch. -/
def ByContour (G : SimpleGraph V) :=
  ∃ (m r : V) (ns ls : List V) (es : List (V × V)),
    Trace r ns ls es ∧ es ≠ [] ∧
    (m :: ns).Nodup ∧ (∀ v, v ∈ m :: ns) ∧
    ∀ x y, G.Adj x y ↔ TreeEdge ((m,r) :: es) x y ∨ PathEdge (m :: (ls ++ [m])) x y

def Pair (a b x y : V) := (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem next_append {l r : List V} {a b : V} (u : l.getLast? = some a)
    (v : r.head? = some b) (x y : V) :
    Next x y (l ++ r) ↔ Next x y l ∨ Next x y r ∨ (a = x ∧ b = y) := by
  induction l with
  | nil => contradiction
  | cons h t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton,Option.some.injEq] at u
      subst a
      simp [Next,v,or_comm]
    | cons z zs =>
      have w : (z :: zs).getLast? = some a := by simpa using u
      simp only [List.cons_append,Next,List.head?_cons] at *
      rw [ih w]
      tauto

theorem path_append {l r : List V} {a b : V} (u : l.getLast? = some a)
    (v : r.head? = some b) (x y : V) :
    PathEdge (l ++ r) x y ↔ PathEdge l x y ∨ PathEdge r x y ∨ Pair a b x y := by
  unfold PathEdge Pair
  rw [next_append u v, next_append u v]
  tauto

theorem path_cycle {l : List V} {a b : V} (u : l.head? = some a)
    (v : l.getLast? = some b) (m x y : V) :
    PathEdge (m :: (l ++ [m])) x y ↔ PathEdge l x y ∨ Pair m a x y ∨ Pair m b x y := by
  have h : (l ++ [m]).head? = some a := by simp [u]
  change PathEdge ([m] ++ (l ++ [m])) x y ↔ _
  rw [path_append (a:=m) (by rfl) h,path_append v (b:=m) (by rfl)]
  have n : ¬ PathEdge [m] x y := by simp [PathEdge,Next]
  have p : Pair b m x y ↔ Pair m b x y := by unfold Pair; tauto
  rw [p]
  tauto

theorem tree_cons (a b x y : V) (es : List (V × V)) :
    TreeEdge ((a,b)::es) x y ↔ Pair a b x y ∨ TreeEdge es x y := by
  simp only [TreeEdge,List.mem_cons,Prod.mk.injEq,Pair]
  simp only [eq_comm (a:=x),eq_comm (a:=y)]
  tauto

theorem tree_append (x y : V) (es fs : List (V × V)) :
    TreeEdge (es ++ fs) x y ↔ TreeEdge es x y ∨ TreeEdge fs x y := by
  simp only [TreeEdge,List.mem_append]
  tauto

def MapEdge (f : U → V) (A : U → U → Prop) (x y : V) :=
  ∃ i j, A i j ∧ f i = x ∧ f j = y

def extend (z : V) (f : U → V) (g : W → V) : Branch U W → V
  | apex => z
  | lhs x => f x
  | rhs y => g y

theorem map_fork (l r : Fan) (z : V) (f : l.V → V) (g : r.V → V) (x y : V) :
    MapEdge (extend z f g) (l.fork r).adj x y ↔
      Pair z (f (l.p root)) x y ∨ Pair z (g (r.p root)) x y ∨
      MapEdge f l.adj x y ∨ MapEdge g r.adj x y ∨
      Pair (f (l.p last)) (g (r.p first)) x y := by
  constructor
  · rintro ⟨(_|u|u),(_|v|v),h,rfl,rfl⟩
    · cases h
    · cases h; exact .inl (.inl ⟨rfl,rfl⟩)
    · cases h; exact .inr (.inl (.inl ⟨rfl,rfl⟩))
    · cases h; exact .inl (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inr (.inl ⟨_,_,h,rfl,rfl⟩))
    · obtain ⟨rfl,rfl⟩ := h
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
    · cases h; exact .inr (.inl (.inr ⟨rfl,rfl⟩))
    · obtain ⟨rfl,rfl⟩ := h
      exact .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
    · exact .inr (.inr (.inr (.inl ⟨_,_,h,rfl,rfl⟩)))
  · rintro ((⟨a,b⟩|⟨a,b⟩)|(⟨a,b⟩|⟨a,b⟩)|⟨i,j,e,a,b⟩|⟨i,j,e,a,b⟩|(⟨a,b⟩|⟨a,b⟩))
    · exact ⟨apex,lhs _,rfl,a,b⟩
    · exact ⟨lhs _,apex,rfl,b,a⟩
    · exact ⟨apex,rhs _,rfl,a,b⟩
    · exact ⟨rhs _,apex,rfl,b,a⟩
    · exact ⟨lhs i,lhs j,e,a,b⟩
    · exact ⟨rhs i,rhs j,e,a,b⟩
    · exact ⟨lhs _,rhs _,⟨rfl,rfl⟩,a,b⟩
    · exact ⟨rhs _,lhs _,⟨rfl,rfl⟩,b,a⟩

structure Drawing (t : Tree) (f : (fan t).V → V) (z : V) (ns ls : List V)
    (es : List (V × V)) : Prop where
  trace : Trace z ns ls es
  nonempty : es ≠ [] ↔ t ≠ .leaf
  atRoot : f ((fan t).p root) = z
  hd : ls.head? = some (f ((fan t).p first))
  tl : ls.getLast? = some (f ((fan t).p last))
  vertices : ∀ v, v ∈ ns ↔ ∃ i, f i = v
  nodup : ns.Nodup ↔ Function.Injective f
  edges : ∀ x y, MapEdge f (fan t).adj x y ↔ TreeEdge es x y ∨ PathEdge ls x y

theorem draw_leaf (x : V) : Drawing .leaf (fun _ => x) x [x] [x] [] := by
  refine ⟨.single x,by simp,rfl,rfl,rfl,?_,?_,?_⟩
  · intro v
    constructor
    · intro h; exact ⟨(),(List.mem_singleton.mp h).symm⟩
    · rintro ⟨_,rfl⟩; exact .head _
  · exact ⟨fun _ => fun ⟨⟩ ⟨⟩ _ => rfl,fun _ => by simp⟩
  · intro u v
    simp [MapEdge,fan,Fan.tip,TreeEdge,PathEdge,Next]

theorem fork_nodup {f : U → V} {g : W → V} {z : V} {xs ys : List V}
    (a : ∀ v, v ∈ xs ↔ ∃ i, f i = v) (b : ∀ v, v ∈ ys ↔ ∃ i, g i = v)
    (l : xs.Nodup ↔ Function.Injective f) (r : ys.Nodup ↔ Function.Injective g) :
    (z::(xs++ys)).Nodup ↔ Function.Injective (extend z f g) := by
  rw [List.nodup_cons,List.nodup_append,List.mem_append,l,r]
  constructor
  · rintro ⟨nz,lf,rg,dis⟩ ( _|i|i ) ( _|j|j ) e
    · rfl
    · exact (nz (.inl ((a _).mpr ⟨j,e.symm⟩))).elim
    · exact (nz (.inr ((b _).mpr ⟨j,e.symm⟩))).elim
    · exact (nz (.inl ((a _).mpr ⟨i,e⟩))).elim
    · exact congrArg lhs (lf e)
    · exact (dis _ ((a _).mpr ⟨i,rfl⟩) _ ((b _).mpr ⟨j,rfl⟩) e).elim
    · exact (nz (.inr ((b _).mpr ⟨i,e⟩))).elim
    · exact (dis _ ((a _).mpr ⟨j,rfl⟩) _ ((b _).mpr ⟨i,rfl⟩) e.symm).elim
    · exact congrArg rhs (rg e)
  · intro h
    refine ⟨?_,fun i j e => Branch.lhs.inj (@h (lhs i) (lhs j) e),
      fun i j e => Branch.rhs.inj (@h (rhs i) (rhs j) e),?_⟩
    · rintro (hx|hy)
      · obtain ⟨i,d⟩ := (a _).mp hx
        cases @h (lhs i) apex d
      · obtain ⟨i,d⟩ := (b _).mp hy
        cases @h (rhs i) apex d
    · intro x u y v e
      obtain ⟨i,p⟩ := (a _).mp u
      obtain ⟨j,q⟩ := (b _).mp v
      cases @h (lhs i) (rhs j) ((p.trans e).trans q.symm)

theorem draw_node {l r : Tree} {f : (fan l).V → V} {g : (fan r).V → V}
    {x y xs ys ls rs es fs} (z : V) (h : Drawing l f x xs ls es)
    (k : Drawing r g y ys rs fs) : Drawing (.node l r) (extend z f g) z
      (z::(xs++ys)) (ls++rs) ((z,x)::(z,y)::(es++fs)) := by
  refine ⟨.fork _ h.trace k.trace,by simp,rfl,?_,?_,?_,
    fork_nodup h.vertices k.vertices h.nodup k.nodup,?_⟩
  · rw [List.head?_append,h.hd]; rfl
  · rw [List.getLast?_append,k.tl]; rfl
  · intro v
    rw [List.mem_cons,List.mem_append,h.vertices,k.vertices]
    constructor
    · rintro (e|⟨i,e⟩|⟨i,e⟩)
      · exact ⟨apex,e.symm⟩
      · exact ⟨lhs i,e⟩
      · exact ⟨rhs i,e⟩
    · rintro ⟨(_|i|i),e⟩
      · exact .inl e.symm
      · exact .inr (.inl ⟨i,e⟩)
      · exact .inr (.inr ⟨i,e⟩)
  · intro u v
    change MapEdge (extend z f g) ((fan l).fork (fan r)).adj u v ↔ _
    rw [map_fork,h.atRoot,k.atRoot,h.edges,k.edges,tree_cons,tree_cons,
      tree_append,path_append h.tl k.hd]
    tauto

theorem to_tree {z : V} {ns ls es} (q : Trace z ns ls es) :
    ∃ t f, Drawing t f z ns ls es := by
  induction q with
  | single x => exact ⟨_,_,draw_leaf x⟩
  | fork z _ _ ih ik =>
    obtain ⟨_,_,h⟩ := ih
    obtain ⟨_,_,k⟩ := ik
    exact ⟨_,_,draw_node z h k⟩

theorem from_tree (t : Tree) (f : (fan t).V → V) :
    ∃ z ns ls es, Drawing t f z ns ls es := by
  induction t with
  | leaf =>
    have e : f = fun _ => f () := by funext x; cases x; rfl
    rw [e]
    exact ⟨_,_,_,_,draw_leaf _⟩
  | node l r il ir =>
    obtain ⟨_,_,_,_,h⟩ := il (fun x => f (lhs x))
    obtain ⟨_,_,_,_,k⟩ := ir (fun y => f (rhs y))
    have e : f = extend (f apex) (fun x : (fan l).V => f (lhs x))
        (fun y : (fan r).V => f (rhs y)) := by funext x; cases x <;> rfl
    rw [e]
    exact ⟨_,_,_,_,draw_node (f apex) h k⟩

def mark (m : V) (f : U → V) : U ⊕ Unit → V
  | .inl i => f i
  | .inr _ => m

theorem map_close (g : Fan) (m : V) (f : g.V → V) (x y : V) :
    MapEdge (mark m f) g.close x y ↔
    MapEdge f g.adj x y ∨ ∃ i, Pair m (f (g.p i)) x y := by
  constructor
  · rintro ⟨(u|⟨⟩),(v|⟨⟩),h,rfl,rfl⟩
    · exact .inl ⟨_,_,h,rfl,rfl⟩
    · obtain ⟨i,rfl⟩ := h
      exact .inr ⟨i,.inr ⟨rfl,rfl⟩⟩
    · obtain ⟨i,rfl⟩ := h
      exact .inr ⟨i,.inl ⟨rfl,rfl⟩⟩
    · cases h
  · rintro (⟨i,j,e,a,b⟩ | ⟨i,(⟨a,b⟩|⟨a,b⟩)⟩)
    · exact ⟨.inl i,.inl j,e,a,b⟩
    · exact ⟨.inr (),.inl (g.p i),⟨i,rfl⟩,a,b⟩
    · exact ⟨.inl (g.p i),.inr (),⟨i,rfl⟩,b,a⟩

theorem closed_edges {t : Tree} {f : (fan t).V → V} {z ns ls es}
    (d : Drawing t f z ns ls es) (m x y : V) :
    MapEdge (mark m f) (Graph t) x y ↔
    TreeEdge ((m,z)::es) x y ∨ PathEdge (m::(ls++[m])) x y := by
  rw [Graph,map_close,d.edges,tree_cons,path_cycle d.hd d.tl]
  have q : (∃ i, Pair m (f ((fan t).p i)) x y) ↔ Pair m z x y ∨
      Pair m (f ((fan t).p first)) x y ∨ Pair m (f ((fan t).p last)) x y := by
    rw [← d.atRoot]
    constructor
    · rintro ⟨(_|_|_),h⟩ <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
    · rintro (h|h|h)
      · exact ⟨root,h⟩
      · exact ⟨first,h⟩
      · exact ⟨last,h⟩
  rw [q]
  tauto

theorem marked_bijective {t : Tree} {f : (fan t).V → V} {z ns ls es}
    (d : Drawing t f z ns ls es) (m : V) :
    Function.Bijective (mark m f) ↔ (m::ns).Nodup ∧ ∀ v, v ∈ m::ns := by
  rw [List.nodup_cons,d.nodup]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨⟨?_,fun i j e => Sum.inl.inj (@h (.inl i) (.inl j) e)⟩,?_⟩
    · intro a
      obtain ⟨i,e⟩ := (d.vertices _).mp a
      cases @h (.inl i) (.inr ()) e
    · intro v
      obtain ⟨(i|⟨⟩),rfl⟩ := k v
      · exact .tail _ ((d.vertices _).mpr ⟨i,rfl⟩)
      · exact .head _
  · rintro ⟨⟨nm,h⟩,k⟩
    constructor
    · rintro (i|⟨⟩) (j|⟨⟩) e
      · exact congrArg Sum.inl (h e)
      · exact (nm ((d.vertices _).mpr ⟨_,e⟩)).elim
      · exact (nm ((d.vertices _).mpr ⟨_,e.symm⟩)).elim
      · rfl
    · intro v
      rcases List.mem_cons.mp (k v) with rfl|p
      · exact ⟨.inr (),rfl⟩
      · obtain ⟨i,e⟩ := (d.vertices _).mp p
        exact ⟨.inl i,e⟩

theorem contour_iff {G : SimpleGraph V} : ByContour G ↔ CubicHalin G := by
  constructor
  · rintro ⟨m,z,ns,ls,es,tg,em,nd,all,edge⟩
    obtain ⟨t,f,d⟩ := to_tree tg
    let e := Equiv.ofBijective _ ((marked_bijective d m).mpr ⟨nd,all⟩)
    refine ⟨t,d.nonempty.mp em,e.symm,?_⟩
    intro x y
    rw [edge,← closed_edges d]
    constructor
    · rintro ⟨i,j,h,rfl,rfl⟩
      change Graph t (e.symm (e i)) (e.symm (e j))
      simpa using h
    · intro h
      exact ⟨_,_,h,e.apply_symm_apply x,e.apply_symm_apply y⟩
  · rintro ⟨t,nt,e,adj⟩
    let f := fun x => e.symm (.inl x)
    let m := e.symm (.inr ())
    obtain ⟨z,ns,ls,es,d⟩ := from_tree t f
    have eq : mark m f = e.symm := by funext x; cases x <;> rfl
    have v := (marked_bijective d m).mp (by rw [eq]; exact e.symm.bijective)
    refine ⟨m,z,ns,ls,es,d.trace,d.nonempty.mpr nt,v.1,v.2,?_⟩
    intro x y
    rw [adj,← closed_edges d,eq]
    constructor
    · intro h
      exact ⟨_,_,h,e.symm_apply_apply x,e.symm_apply_apply y⟩
    · rintro ⟨i,j,h,rfl,rfl⟩
      simpa using h

end Contour
end Halin.Whole
#print axioms Halin.Whole.Contour.contour_iff
