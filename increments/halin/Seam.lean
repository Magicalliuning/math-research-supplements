import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.Basic

/-!
A local gluing theorem for simple graphs. The cut edges have distinct
colours. A port need not be separated from the other ports on its side.
-/
namespace Halin
variable {V W I C : Type}

/-- An undirected internal arc relation and the real ends of cut edges. -/
structure Side (V I C : Type) where
  arc : V → C → V → Prop
  rev : ∀ {x a y}, arc x a y → arc y a x
  p : I → V

def Proper (E : V → C → V → Prop) :=
  ∀ ⦃x a y z⦄, E x a y → E x a z → y = z

def Seen (E : V → C → V → Prop) (x : V) (b : C) := ∃ y, E x b y

/-- At the centre x of a four-edge walk with alternating, distinct colours,
the two opposite continuations cannot both exist. -/
def Guard (E : V → C → V → Prop) (H : V → C → Prop) :=
  ∀ ⦃x a y b z⦄, a ≠ b → E x a y → E x b z → H y b → H z a → False

def Star (E : V → C → V → Prop) := Proper E ∧ Guard E (Seen E)

variable (s : Side V I C) (t : Side W I C) (c : I → C)
def Side.has (s : Side V I C) (c : I → C) (x : V) (b : C) :=
  Seen s.arc x b ∨ ∃ i, s.p i = x ∧ c i = b

/-- Tests with two internal middle edges, including continuations by stubs. -/
structure Ready (s : Side V I C) (c : I → C) : Prop where
  proper : Proper s.arc
  free : ∀ i y, ¬s.arc (s.p i) (c i) y
  guard : Guard s.arc (s.has c)

def Join : V ⊕ W → C → V ⊕ W → Prop
  | .inl x, a, .inl y => s.arc x a y
  | .inr x, a, .inr y => t.arc x a y
  | .inl x, a, .inr y => ∃ i, s.p i = x ∧ c i = a ∧ t.p i = y
  | .inr y, a, .inl x => ∃ i, t.p i = y ∧ c i = a ∧ s.p i = x

theorem seenL (x : V) (b : C) :
    Seen (Join s t c) (.inl x) b ↔ s.has c x b := by
  constructor
  · rintro ⟨(y|y),h⟩
    · exact .inl ⟨y,h⟩
    · obtain ⟨i,r,u,_⟩ := h
      exact .inr ⟨i,r,u⟩
  · rintro (⟨y,h⟩|⟨i,r,u⟩)
    · exact ⟨.inl y,h⟩
    · exact ⟨.inr (t.p i),i,r,u,rfl⟩

theorem seenR (x : W) (b : C) :
    Seen (Join s t c) (.inr x) b ↔ t.has c x b := by
  constructor
  · rintro ⟨(y|y),h⟩
    · obtain ⟨i,r,u,_⟩ := h
      exact .inr ⟨i,r,u⟩
    · exact .inl ⟨y,h⟩
  · rintro (⟨y,h⟩|⟨i,r,u⟩)
    · exact ⟨.inr y,h⟩
    · exact ⟨.inl (s.p i),i,r,u,rfl⟩

def Long (i : I) (b : C) := ∃ y, s.arc (s.p i) b y ∧ s.has c y (c i)

/-- Number of further steps after a stub, saturated at two. -/
noncomputable def height (i : I) (b : C) : Nat := by
  classical
  exact if Long s c i b then 2 else if s.has c (s.p i) b then 1 else 0

def Fits := ∀ i b, c i ≠ b → Long s c i b → ¬ t.has c (t.p i) b

def Fork := ∀ i j, c i ≠ c j → s.p i = s.p j →
  t.has c (t.p i) (c j) → t.has c (t.p j) (c i) → False

theorem lengths :
    (∀ i b, c i ≠ b → height s c i b + height t c i b ≤ 2) ↔
    Fits s t c ∧ Fits t s c := by
  classical
  have aux {U : Type} (u : Side U I C) (i : I) (b : C) (h : Long u c i b) :
      u.has c (u.p i) b := by
    obtain ⟨y,e,_⟩ := h
    exact .inl ⟨y,e⟩
  constructor
  · intro h
    constructor
    · intro i b ne l r
      specialize h i b ne
      unfold height at h
      split_ifs at h <;> contradiction
    · intro i b ne l r
      specialize h i b ne
      unfold height at h
      split_ifs at h <;> contradiction
  · rintro ⟨f,g⟩ i b ne
    specialize f i b ne
    specialize g i b ne
    have u := aux s i b
    have v := aux t i b
    unfold height
    split_ifs <;> first | omega | solve_by_elim

theorem cut_iff (hc : Function.Injective c) :
    Star (Join s t c) ↔ Ready s c ∧ Ready t c ∧ Fits s t c ∧ Fits t s c ∧
      Fork s t c ∧ Fork t s c := by
  constructor
  · rintro ⟨p,g⟩
    have L (i : I) : Join s t c (.inl (s.p i)) (c i) (.inr (t.p i)) :=
      ⟨i,rfl,rfl,rfl⟩
    have R (i : I) : Join s t c (.inr (t.p i)) (c i) (.inl (s.p i)) :=
      ⟨i,rfl,rfl,rfl⟩
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
    · intro x a y z e d
      exact Sum.inl.inj (@p (.inl x) a (.inl y) (.inl z) e d)
    · intro i y e
      cases @p _ _ _ (.inl y) (L i) e
    · intro x a y b z ne e d u v
      exact @g (.inl x) a (.inl y) b (.inl z) ne e d
        ((seenL ..).mpr u) ((seenL ..).mpr v)
    · intro x a y z e d
      exact Sum.inr.inj (@p (.inr x) a (.inr y) (.inr z) e d)
    · intro i y e
      cases @p _ _ _ (.inr y) (R i) e
    · intro x a y b z ne e d u v
      exact @g (.inr x) a (.inr y) b (.inr z) ne e d
        ((seenR ..).mpr u) ((seenR ..).mpr v)
    · rintro i b ne ⟨z,d,v⟩ u
      exact @g _ _ _ b (.inl z) ne (L i) d ((seenR ..).mpr u) ((seenL ..).mpr v)
    · rintro i b ne ⟨z,d,v⟩ u
      exact @g _ _ _ b (.inr z) ne (R i) d ((seenL ..).mpr u) ((seenR ..).mpr v)
    · intro i j ne eq u v
      exact @g _ _ _ _ (.inr (t.p j)) ne (L i) ⟨j,eq.symm,rfl,rfl⟩
        ((seenR ..).mpr u) ((seenR ..).mpr v)
    · intro i j ne eq u v
      exact @g _ _ _ _ (.inl (s.p j)) ne (R i) ⟨j,eq.symm,rfl,rfl⟩
        ((seenL ..).mpr u) ((seenL ..).mpr v)
  · rintro ⟨l,r,f,k,m,n⟩
    constructor
    · rintro (x|x) a (y|y) (z|z) e d <;> simp only [Join] at e d
      · exact congrArg Sum.inl (l.proper e d)
      · obtain ⟨i,rfl,rfl,rfl⟩ := d
        exact (l.free _ _ e).elim
      · obtain ⟨i,rfl,rfl,rfl⟩ := e
        exact (l.free _ _ d).elim
      · obtain ⟨i,rfl,rfl,rfl⟩ := e
        obtain ⟨j,_,h,rfl⟩ := d
        rw [hc h]
      · obtain ⟨i,rfl,rfl,rfl⟩ := e
        obtain ⟨j,_,h,rfl⟩ := d
        rw [hc h]
      · obtain ⟨i,rfl,rfl,rfl⟩ := e
        exact (r.free _ _ d).elim
      · obtain ⟨i,rfl,rfl,rfl⟩ := d
        exact (r.free _ _ e).elim
      · exact congrArg Sum.inr (r.proper e d)
    · rintro (x|x) a (y|y) b (z|z) ne e d u v <;>
        simp only [Join] at e d <;> simp only [seenL,seenR] at u v
      · exact l.guard ne e d u v
      · obtain ⟨i,rfl,rfl,rfl⟩ := d
        exact f i a (Ne.symm ne) ⟨_,e,u⟩ v
      · obtain ⟨i,rfl,rfl,rfl⟩ := e
        exact f i b ne ⟨_,d,v⟩ u
      · obtain ⟨i,rfl,rfl,rfl⟩ := e
        obtain ⟨j,h,rfl,rfl⟩ := d
        exact m i j ne h.symm u v
      · obtain ⟨i,rfl,rfl,rfl⟩ := e
        obtain ⟨j,h,rfl,rfl⟩ := d
        exact n i j ne h.symm u v
      · obtain ⟨i,rfl,rfl,rfl⟩ := e
        exact k i b ne ⟨_,d,v⟩ u
      · obtain ⟨i,rfl,rfl,rfl⟩ := d
        exact k i a (Ne.symm ne) ⟨_,e,u⟩ v
      · exact r.guard ne e d u v

theorem gluing (hc : Function.Injective c) :
    Star (Join s t c) ↔ Ready s c ∧ Ready t c ∧
      (∀ i b, c i ≠ b → height s c i b + height t c i b ≤ 2) ∧
      Fork s t c ∧ Fork t s c := by
  rw [cut_iff s t c hc, lengths, and_assoc]


theorem separated {u : Side V I C} (h : Function.Injective u.p) (v : Side W I C)
    (d : I → C) : Fork u v d := by
  intro i j ne e
  exact (ne (congrArg d (h e))).elim

/-- No alternating four-edge simple path or square. The two ends may
coincide. All other pairs of vertices must be distinct. -/
def PathSquare (E : V → C → V → Prop) :=
  ∀ ⦃u v w x y a b⦄, a ≠ b → E u a v → E v b w → E w a x → E x b y →
    u ≠ v → u ≠ w → u ≠ x → v ≠ w → v ≠ x → v ≠ y →
    w ≠ x → w ≠ y → x ≠ y → False

theorem path_square_iff {E : V → C → V → Prop}
    (rev : ∀ ⦃u a v⦄, E u a v → E v a u)
    (ir : ∀ ⦃u a v⦄, E u a v → u ≠ v)
    (unique : ∀ ⦃u a b v⦄, E u a v → E u b v → a = b) :
    Star E ↔ Proper E ∧ PathSquare E := by
  constructor
  · rintro ⟨p,g⟩
    refine ⟨p,?_⟩
    intro u v w x y a b ne e f d k
    exact (g ne d (rev f) ⟨y,k⟩ ⟨u,rev e⟩).elim
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    rintro w a x b v ne d f ⟨y,k⟩ ⟨u,e⟩
    apply h ne (rev e) (rev f) d k (ir (rev e)) _ _ (ir (rev f)) _ _ (ir d) _ (ir k)
    · rintro rfl
      exact ne (unique e (rev f))
    · rintro rfl
      exact ir f (p (rev d) (rev e))
    · rintro rfl
      exact ne (unique d f)
    · rintro rfl
      exact ir d (p (rev f) (rev k))
    · rintro rfl
      exact ne (unique (rev d) k)

end Halin
#print axioms Halin.gluing
#print axioms Halin.path_square_iff
