import Fork
namespace Halin.Whole
open Port Branch

variable {V W : Type} {s : Part V} {t : Part W} {l r w : Profile} {tl tr : Bool}

theorem rflip {a b c d} (h : RootHas a b c d) : RootHas b a c d := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

/-- Possible turns at the two attached ports of one child. -/
structure Safe (s : Part V) (t : Part W) (l r : Profile) (i j : Port) (u : C) : Prop where
  top : ∀ d, d ≠ label l root →
    Long s (label l) root d → RootHas (label l root) (label r root) u d → False
  bridge : ∀ d, d ≠ label l i →
    Long s (label l) i d → t.has (label r) (t.p j) d → False
  both : s.p root = s.p i →
    RootHas (label l root) (label r root) u (label l i) →
    t.has (label r) (t.p j) (label l root) → False

theorem arm_safe {i j : Port} {x y u : Row} (n : root ≠ i)
    (a : Apart s tl) (b : Bound s l) (c : Bound t r)
    (eq : label l i = label r j)
    (h : Arm tl (l root) x (l i) (r root) (r j) u y) :
    Safe s t l r i j u.mark := by
  obtain ⟨_,nb,nu,bridge,_,_,tip⟩ := h
  constructor
  · intro d ne e h
    rcases h with h|h|h
    · exact ne h
    · subst d; exact nb (b.far _ _ e)
    · subst d; exact nu (b.far _ _ e)
  · intro d ne e h
    exact bridge d (b.far _ _ e) (c.near j d (fun p => ne (p.trans eq.symm)) h)
  · intro g d e
    have ne : label l root ≠ label l i := fun p => n (b.properPins g p)
    have q := c.near j _ (fun p => ne (p.trans eq.symm)) e
    rcases d with f|f
    · exact ne f.symm
    · exact (tip (a n g)).1 f q

/-- Properness of all internal edges and the remaining stubs. -/
theorem fork_proper (b : Bound s l) (c : Bound t r)
    (eq : label l last = label r first) (n : label l root ≠ label r root) :
    Proper (mergePart s t l r).arc := by
  have nw : ∀ {x : V}, x = s.p root → x = s.p last → label l root ≠ label l last := by
    intro x u v g
    exact (by decide : root ≠ last) (b.properPins (u.symm.trans v) g)
  have ne : ∀ {x : W}, x = t.p root → x = t.p first → label r root ≠ label l last := by
    intro x u v g
    exact (by decide : root ≠ first) (c.properPins (u.symm.trans v) (g.trans eq))
  have no (y : W) : ¬ t.arc (t.p first) (label l last) y := by
    rw [eq]; exact c.free _ _
  rintro (_|x|x) a (_|y|y) (_|z|z) e d <;>
    simp only [mergePart,forkPart] at e d
  all_goals first | contradiction | rfl |
    exact congrArg lhs (b.proper e d) | exact congrArg rhs (c.proper e d) |
    exact congrArg lhs (e.1.trans d.1.symm) | exact congrArg rhs (e.1.trans d.1.symm) |
    exact congrArg rhs (e.2.1.trans d.2.1.symm) |
    exact (n (e.2.symm.trans d.2)).elim | exact (n (d.2.symm.trans e.2)).elim |
    exact (nw e.1 d.1 (e.2.symm.trans d.2.2)).elim |
    exact (nw d.1 e.1 (d.2.symm.trans e.2.2)).elim |
    exact (ne e.1 d.2.1 (e.2.symm.trans d.2.2)).elim |
    exact (ne d.1 e.2.1 (d.2.symm.trans e.2.2)).elim | skip
  all_goals
    exfalso
    first
    | obtain ⟨rfl,rfl⟩ := e; first | exact b.free _ _ d | exact c.free _ _ d
    | obtain ⟨rfl,rfl⟩ := d; first | exact b.free _ _ e | exact c.free _ _ e
    | obtain ⟨rfl,rfl,rfl⟩ := e; first | exact b.free _ _ d | exact no _ d
    | obtain ⟨rfl,rfl,rfl⟩ := d; first | exact b.free _ _ e | exact no _ e

theorem fork_free (b : Bound s l) (c : Bound t r)
    (eq : label l last = label r first)
    (a : label l root ≠ label w root) (d : label r root ≠ label w root)
    (x : label l first = label w first) (y : label r last = label w last) :
    ∀ i z, ¬ (mergePart s t l r).arc ((mergePart s t l r).p i) (label w i) z := by
  rintro (_|_|_) (_|z|z) h <;> simp only [mergePart,forkPart,triple] at h
  · exact a h.2.symm
  · exact d h.2.symm
  · exact (by decide : first ≠ root) (b.properPins h.1 (x.trans h.2))
  · rw [← x] at h; exact b.free _ _ h
  · exact (by decide : first ≠ last) (b.properPins h.1 (x.trans h.2.2))
  · exact (by decide : last ≠ root) (c.properPins h.1 (y.trans h.2))
  · exact (by decide : last ≠ first) (c.properPins h.2.1 ((y.trans h.2.2).trans eq))
  · rw [← y] at h; exact c.free _ _ h

theorem fork_guard (b : Bound s l) (c : Bound t r)
    (eq : label l last = label r first)
    (x : label l first = label w first) (y : label r last = label w last)
    (atRoot : (l root).near (label r root) = true → (r root).near (label l root) ≠ true)
    (left : Safe s t l r last first (label w root))
    (right : Safe t s r l first last (label w root)) :
    Guard (mergePart s t l r).arc ((mergePart s t l r).has (label w)) := by
  have L := @left_seen V W s t l r w
  have R := @right_seen V W s t l r w
  have center : ∀ {i j}, i ≠ j → s.has (label l) (s.p root) j →
      t.has (label r) (t.p root) i → i = label l root → j = label r root → False := by
    rintro i j n u v rfl rfl
    exact atRoot (b.near root _ n.symm u) (c.near root _ n v)
  rintro (_|v|v) a (_|p|p) d (_|q|q) n e g u z <;>
    simp only [mergePart,forkPart] at e g
  all_goals first | contradiction | exact n (e.2.trans g.2.symm) |
    exact n (e.2.2.trans g.2.2.symm) |
    exact b.guard n e g (L x u) (L x z) |
    exact c.guard n e g (R y eq u) (R y eq z) | skip
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨rfl,rfl⟩ := g
    exact center n (L x u) (R y eq z) rfl rfl
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨rfl,rfl⟩ := g
    exact center n.symm (L x z) (R y eq u) rfl rfl
  · obtain ⟨rfl,rfl⟩ := e
    exact left.top _ n.symm ⟨_,g,L x z⟩ (top_seen u)
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨h,rfl,rfl⟩ := g
    exact left.both h (top_seen u) (R y eq z)
  · obtain ⟨rfl,rfl⟩ := g
    exact left.top _ n ⟨_,e,L x u⟩ (top_seen z)
  · obtain ⟨rfl,rfl,rfl⟩ := g
    exact left.bridge _ n ⟨_,e,L x u⟩ (R y eq z)
  · obtain ⟨rfl,rfl⟩ := g
    obtain ⟨h,rfl,rfl⟩ := e
    exact left.both h (top_seen z) (R y eq u)
  · obtain ⟨rfl,rfl,rfl⟩ := e
    exact left.bridge _ n.symm ⟨_,g,L x z⟩ (R y eq u)
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨rfl,h,rfl⟩ := g
    rw [eq] at u
    exact right.both h (rflip (top_seen u)) (L x z)
  · obtain ⟨rfl,rfl⟩ := e
    exact right.top _ n.symm ⟨_,g,R y eq z⟩ (rflip (top_seen u))
  · obtain ⟨rfl,rfl⟩ := g
    obtain ⟨rfl,h,rfl⟩ := e
    rw [eq] at z
    exact right.both h (rflip (top_seen z)) (L x u)
  · obtain ⟨rfl,rfl,rfl⟩ := e
    rw [eq] at z n
    exact right.bridge _ n.symm ⟨_,g,R y eq z⟩ (L x u)
  · obtain ⟨rfl,rfl⟩ := g
    exact right.top _ n ⟨_,e,R y eq u⟩ (rflip (top_seen z))
  · obtain ⟨rfl,rfl,rfl⟩ := g
    rw [eq] at u n
    exact right.bridge _ n ⟨_,e,R y eq u⟩ (L x z)

theorem fork_ok (b : Bound s l) (c : Bound t r) (al : Apart s tl) (ar : Apart t tr)
    (h : Step tl tr l r w) : OpenOK (mergePart s t l r) (label w) := by
  obtain ⟨eq,n,a,d,_,_,_,_,turn,hl,hr⟩ := h
  refine ⟨⟨fork_proper b c eq n,fork_free b c eq a d hl.1 hr.1,?_⟩,?_⟩
  · exact fork_guard b c eq hl.1 hr.1 turn
      (arm_safe (by decide) al b c eq hl)
      (arm_safe (by decide) ar c b eq.symm hr)
  · rintro (_|_|_) (_|_|_) p _ <;> first | rfl | cases p

end Halin.Whole
#print axioms Halin.Whole.fork_ok
