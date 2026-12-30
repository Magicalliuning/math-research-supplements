import Std
set_option autoImplicit false
namespace Bridge

/-- Given a common helper with vertices c,d,h, neither original edge
    through a can serve as a new external edge. -/
theorem common {V : Type} (old : V → V → Prop) (a c d h x y : V)
    (ac : old a c) (ad : old a d)
    (left : x=d ∨ x=h) (right : y=c ∨ y=h)
    (ax : ¬ old a x) (ay : ¬ old a y) : x = y :=
  (left.resolve_left (fun p => ax (p.symm ▸ ad))).trans
   (right.resolve_left (fun p => ay (p.symm ▸ ac))).symm

/-- Each of two obstructions rules out at most one of three choices. -/
theorem three {V : Type} (x y z : V) (a b : V → Prop)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (f : ∀ i j, a i → a j → i = j) (g : ∀ i j, b i → b j → i = j) :
    ∃ i, (i=x ∨ i=y ∨ i=z) ∧ ¬ a i ∧ ¬ b i := by
  by_cases hx : a x
  · have ay : ¬ a y := fun t => xy (f _ _ hx t)
    have az : ¬ a z := fun t => xz (f _ _ hx t)
    by_cases hy : b y
    · exact ⟨z, .inr (.inr rfl), az, fun t => yz (g _ _ hy t)⟩
    · exact ⟨y, .inr (.inl rfl), ay, hy⟩
  · by_cases bx : b x
    · have by' : ¬ b y := fun t => xy (g _ _ bx t)
      have bz : ¬ b z := fun t => xz (g _ _ bx t)
      by_cases ay : a y
      · exact ⟨z, .inr (.inr rfl), fun t => yz (f _ _ ay t), bz⟩
      · exact ⟨y, .inr (.inl rfl), ay, by'⟩
    · exact ⟨x, .inl rfl, hx, bx⟩

theorem remote {V : Type} (p b d l : V)
    (repeatEdge : p ≠ b) (absent : p ≠ d) (purchased : p ≠ l) :
    ¬ (p = b ∨ p = d ∨ p = l) := by
  rintro (h|h|h)
  · exact repeatEdge h
  · exact absent h
  · exact purchased h

theorem localRange (t b a : Nat) (one : t ≤ 3) (portion : a+b = t) :
    a + 2*b ≤ 6 ∧ 3 + 2*2 ≤ 7 := by omega

theorem saving (k a b q d independent : Nat) (size : k=a+b+q)
    (split : 3*d ≤ 2*independent) :
    3*q + 2*b + 2*a + d + (d+1)/2 ≤ 2*k + q + independent := by omega

/-- Perfect local matchings in the three-row obstruction.
    The first coordinate selects the horizontal edges that remain.
    The second coordinate records which column-link pair is used. -/
inductive Perfect where
  | horizontal
  | first
  | second
  deriving DecidableEq

def masks : List (List Nat) :=
  [[], [0], [1], [2], [0,1], [0,2], [1,2], [0,1,2]]

def compatible (rows : List Nat) (p : Perfect) : Bool :=
  match p with
  | .horizontal => rows.isEmpty
  | .first => !(rows.contains 2)
  | .second => !(rows.contains 1)

def distinct (p q : Perfect) : Bool := p == .horizontal || p != q
def table : List Perfect := [.horizontal,.first,.second]

def check (rows : List Nat) : Bool :=
  match rows.length with
  | 0 => true
  | 1 => table.all fun p => table.all fun q => table.all fun r =>
      !(compatible rows p && compatible rows q && compatible rows r &&
        distinct p q && distinct q r && distinct r p)
  | 2 => table.all fun p => table.all fun q =>
      !(compatible rows p && compatible rows q && distinct p q)
  | _ => table.all fun p => !(compatible rows p)

theorem obstruction : masks.all check = true := by decide

theorem rowCount (r n : Nat) (cases : r ≤ 3)
    (a : r=0 → n≤9) (b : r=1 → n≤8)
    (c : r=2 → n≤7) (d : r=3 → n≤6) : n+r ≤ 9 := by omega

#print axioms common
#print axioms three
#print axioms remote
#print axioms localRange
#print axioms saving
#print axioms obstruction
#print axioms rowCount
end Bridge
