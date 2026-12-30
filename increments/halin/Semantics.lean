import Classification

namespace Halin
namespace Tree

theorem first_dvd (t : Tree) (n d : Nat) (h : d ∣ n+1) : d ∣ t.first n + 1 := by
  induction t generalizing n with
  | leaf => exact h
  | node l r ih _ =>
    apply ih
    rw [show 2*n+1+1 = (n+1)*2 by omega]
    exact Nat.dvd_mul_right_of_dvd h _

theorem last_dvd (t : Tree) (n d : Nat) (h : d ∣ n+2) : d ∣ t.last n + 2 := by
  induction t generalizing n with
  | leaf => exact h
  | node l r _ ih =>
    apply ih
    rw [show 2*n+2+2 = (n+2)*2 by omega]
    exact Nat.dvd_mul_right_of_dvd h _

theorem bridge_ne (l r : Tree) (v : Nat) : l.last (2*v+1) ≠ r.first (2*v+2) := by
  intro h
  have a := l.last_dvd (2*v+1) (2*v+3) ⟨1,by omega⟩
  have b := r.first_dvd (2*v+2) (2*v+3) ⟨1,by omega⟩
  rw [h] at a
  have w : 2*v+3 ∣ 1 := by
    have t := Nat.dvd_sub a b
    rwa [show r.first (2*v+2) + 2 - (r.first (2*v+2) + 1) = 1 by omega] at t
  have := Nat.le_of_dvd (by decide : 0 < 1) w
  omega

theorem no_loop (t : Tree) (n x : Nat) : (x,x) ∉ t.edges n := by
  induction t generalizing n with
  | leaf => simp [edges]
  | node l r il ir =>
    simp only [edges, List.mem_cons, Prod.mk.injEq, List.mem_append]
    rintro (⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | h | h)
    · omega
    · omega
    · exact bridge_ne l r n h
    · exact il _ h
    · exact ir _ h

theorem outer_sep {t : Tree} (ht : t ≠ leaf) (f : Paint) :
    Function.Injective (t.outside f).p := by
  cases t with
  | leaf => contradiction
  | node l r =>
    intro i j
    have a := first_spec l 1
    have b := last_spec r 2
    have tri : ∀ k : I, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases tri i with rfl|rfl|rfl <;> rcases tri j with rfl|rfl|rfl <;>
      simp [outside,side,ports,first,last] <;> omega
end Tree

structure Simple {V : Type} (s : Side V I C) : Prop where
  ir : ∀ ⦃x a y⦄, s.arc x a y → x ≠ y
  unique : ∀ ⦃x a b y⦄, s.arc x a y → s.arc x b y → a = b

theorem tree_simple (t : Tree) (o : Bool) (f : Paint) : Simple (t.side o f) := by
  constructor
  · rintro x a y ⟨e,_⟩ rfl
    simp only [Tree.darts,List.mem_append,List.mem_map] at e
    rcases e with e|⟨⟨u,v⟩,h,k⟩
    · exact t.no_loop _ _ e
    · cases k
      exact t.no_loop _ _ h
  · exact fun _ _ _ _ e d => e.2.symm.trans d.2

theorem standard {V W : Type} {s : Side V I C} {t : Side W I C}
    (a : Simple s) (b : Simple t) (p : Function.Injective s.p) (c : I → C) :
    Star (Join s t c) ↔ Proper (Join s t c) ∧ PathSquare (Join s t c) := by
  apply path_square_iff
  · rintro (x|x) k (y|y) h
    · exact s.rev h
    · obtain ⟨i,u,v,w⟩ := h
      exact ⟨i,w,v,u⟩
    · obtain ⟨i,u,v,w⟩ := h
      exact ⟨i,w,v,u⟩
    · exact t.rev h
  · rintro (x|x) k (y|y) h e <;> cases e
    · exact a.ir h rfl
    · exact b.ir h rfl
  · rintro (x|x) k l (y|y) h g
    · exact a.unique h g
    · obtain ⟨i,u,rfl,_⟩ := h
      obtain ⟨j,v,rfl,_⟩ := g
      exact congrArg c (p (u.trans v.symm))
    · obtain ⟨i,_,rfl,u⟩ := h
      obtain ⟨j,_,rfl,v⟩ := g
      exact congrArg c (p (u.trans v.symm))
    · exact b.unique h g

theorem original_standard {t : Tree} (ht : t ≠ .leaf) (f : Paint) (c : I → C) :
    Star (Join (t.outside f) cap c) ↔ Function.Injective c ∧
      Proper (Join (t.outside f) cap c) ∧ PathSquare (Join (t.outside f) cap c) := by
  have h : Simple cap := ⟨fun _ _ _ e => False.elim e,fun _ _ _ _ e => False.elim e⟩
  have p := Tree.outer_sep ht f
  rw [standard (tree_simple ..) h p]
  refine ⟨fun w => ⟨?_,w⟩,And.right⟩
  intro i j eq
  have v := @w.1 (.inr ()) (c i) (.inl ((t.outside f).p i)) (.inl ((t.outside f).p j))
    ⟨i,rfl,rfl,rfl⟩ ⟨j,rfl,eq.symm,rfl⟩
  exact p (Sum.inl.inj v)

theorem works_standard (t : Tree) (f : Paint) (e : Input) :
    Works t f e ↔ Proper (Join e.ext (t.inside f) e.c) ∧
      PathSquare (Join e.ext (t.inside f) e.c) :=
  standard (tree_simple ..) (tree_simple ..) e.split.2.1 _

theorem boundary {t : Tree} (ht : t ≠ .leaf) (f : Paint) (e : Input) :
    Works t f e ↔ Ready (t.inside f) e.c ∧
      ∀ i b, e.c i ≠ b →
        height e.ext e.c i b + height (t.inside f) e.c i b ≤ 2 := by
  rw [Works,gluing _ _ _ e.inj]
  exact ⟨fun h => ⟨h.2.1,h.2.2.1⟩,fun h => ⟨e.split.1,h.1,h.2,
    separated e.split.2.1 _ _,separated (Tree.sep ht f) _ _⟩⟩

end Halin
#print axioms Halin.boundary
#print axioms Halin.original_standard
#print axioms Halin.works_standard
