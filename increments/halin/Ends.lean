import Certificates

namespace Halin
namespace Tree
def Linked (es : List Edge) (x y : Nat) := (x,y) ∈ es ∨ (y,x) ∈ es
def PairAt (es : List Edge) (x : Nat) := ∃ y z, y ≠ z ∧ Linked es x y ∧ Linked es x z

theorem liftPair {es ds : List Edge} {x : Nat}
    (h : PairAt es x) (sub : ∀ e ∈ es, e ∈ ds) : PairAt ds x := by
  obtain ⟨y,z,n,a,b⟩ := h
  exact ⟨y,z,n,a.imp (sub _) (sub _),b.imp (sub _) (sub _)⟩

theorem first_spec (t : Tree) (n : Nat) :
    n ≤ t.first n ∧ (n % 2 = 1 → t.first n % 2 = 1) := by
  induction t generalizing n with
  | leaf => simp [first]
  | node l r ih _ =>
    simp only [first]
    specialize ih (2*n+1)
    omega
theorem last_spec (t : Tree) (n : Nat) :
    n ≤ t.last n ∧ (n % 2 = 0 → t.last n % 2 = 0) := by
  induction t generalizing n with
  | leaf => simp [last]
  | node l r _ ih =>
    simp only [last]
    specialize ih (2*n+2)
    omega

theorem sep {t : Tree} (ht : t ≠ leaf) (f : Paint) :
    Function.Injective (t.inside f).p := by
  cases t with
  | leaf => contradiction
  | node l r =>
    intro i j
    have a := first_spec l 1
    have b := last_spec r 2
    have tri : ∀ k : I, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases tri i with rfl|rfl|rfl <;> rcases tri j with rfl|rfl|rfl <;>
      simp [inside,side,ports,first,last] <;> omega

theorem first_pair (l r : Tree) (v : Nat) :
    PairAt ((node l r).edges v) ((node l r).first v) := by
  induction l generalizing r v with
  | leaf =>
    have g := (r.first_spec (2*v+2)).1
    refine ⟨v,r.first (2*v+2),by omega, .inr ?_,.inl ?_⟩ <;> simp [edges,first,last]
  | node a b ih _ =>
    apply liftPair (ih b (2*v+1))
    intro e h
    simp only [edges, List.mem_cons,List.mem_append] at h ⊢
    exact .inr (.inr (.inr (.inl h)))

theorem last_pair (l r : Tree) (v : Nat) :
    PairAt ((node l r).edges v) ((node l r).last v) := by
  induction r generalizing l v with
  | leaf =>
    have g := (l.last_spec (2*v+1)).1
    refine ⟨v,l.last (2*v+1),by omega, .inr ?_,.inr ?_⟩ <;> simp [edges,first,last]
  | node a b _ ih =>
    apply liftPair (ih a (2*v+2))
    intro e h
    simp only [edges, List.mem_cons,List.mem_append] at h ⊢
    exact .inr (.inr (.inr (.inr h)))

theorem linked_arc {t : Tree} {x y : Nat} (f : Paint) (h : Linked (t.edges 0) x y) :
    ∃ b, (t.inside f).arc x b y := by
  rcases h with a|a
  · exact ⟨_,edge f a⟩
  · exact ⟨_,(t.inside f).rev (edge f a)⟩

theorem two {t : Tree} (ht : t ≠ leaf) (f : Paint) (i : I) :
    ∃ x y a b, x ≠ y ∧ (t.inside f).arc ((t.inside f).p i) a x ∧
      (t.inside f).arc ((t.inside f).p i) b y := by
  have h : PairAt (t.edges 0) ((t.inside f).p i) := by
    cases t with
    | leaf => contradiction
    | node l r =>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide) with rfl|rfl|rfl
      · exact ⟨1,2,by decide,.inl (by simp [inside,side,ports,edges]),
          .inl (by simp [inside,side,ports,edges])⟩
      · exact first_pair l r 0
      · exact last_pair l r 0
  obtain ⟨x,y,n,g,d⟩ := h
  obtain ⟨a,hx⟩ := linked_arc f g
  obtain ⟨b,hy⟩ := linked_arc f d
  exact ⟨x,y,a,b,n,hx,hy⟩
end Tree

def MainAt (p : Piece) (i : I) := ∀ b, p.has base (p.p i) b → Primary b

theorem force {t f e} (w : Works t f e) (eq : e.c = base)
    {i} (d : Pressure e i) : MainAt (t.inside f) i := by
  unfold Works at w
  rw [eq] at w
  have g := ((cut_iff _ _ _ base_inj).mp w).2.2.1
  intro b hb
  apply (primary_iff b).mpr
  by_contra h
  have ne : base i ≠ b := by
    intro a
    exact h ((primary_iff b).mp ⟨i,a⟩)
  exact g i b ne (d b (Nat.le_of_not_gt h)) hb

theorem full {t : Tree} (ht : t ≠ .leaf) {f : Paint} (r : Ready (t.inside f) base)
    {i} (m : MainAt (t.inside f) i) (j : I) (ne : i ≠ j) :
    Seen (t.inside f).arc ((t.inside f).p i) (base j) := by
  obtain ⟨x,y,a,b,n,e,d⟩ := t.two ht f i
  obtain ⟨u,rfl⟩ := m a (.inl ⟨x,e⟩)
  obtain ⟨v,rfl⟩ := m b (.inl ⟨y,d⟩)
  have au : i ≠ u := by rintro rfl; exact r.free _ _ e
  have av : i ≠ v := by rintro rfl; exact r.free _ _ d
  have uv : u ≠ v := by rintro rfl; exact n (r.proper e d)
  have all : ∀ i j u v : I, i ≠ j → i ≠ u → i ≠ v → u ≠ v → j = u ∨ j = v := by decide
  rcases all i j u v ne au av uv with rfl|rfl
  · exact ⟨x,e⟩
  · exact ⟨y,d⟩

theorem fullHas {t : Tree} (ht : t ≠ .leaf) {f : Paint} (r : Ready (t.inside f) base)
    {i} (m : MainAt (t.inside f) i) {b} (hb : Primary b) :
    (t.inside f).has base ((t.inside f).p i) b := by
  obtain ⟨j,rfl⟩ := hb
  by_cases ne : i = j
  · exact .inr ⟨i,rfl,congrArg base ne⟩
  · exact .inl (full ht r m j ne)
end Halin
