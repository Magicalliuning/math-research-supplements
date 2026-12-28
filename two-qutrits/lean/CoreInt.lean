import Std
/-! Pure integer computation. All proofs interpreting these functions are
    in the other modules. This module is also suitable for native compilation. -/
namespace Wave.SOS
abbrev T3 := Fin 3
abbrev T9 := T3 × T3
abbrev Triple := T3 → Int
def dotZ (a b : Triple) := a 0*b 0+a 1*b 1+a 2*b 2

/- Tokens -/
def freq (i : T3) : Nat := if i=0 then 0 else if i=1 then 1 else 5
def degree (i : T9) : Nat := freq i.1 + freq i.2
inductive Atom where
  | unity
  | entry (q : Bool) (i j : T9)
  deriving DecidableEq, Inhabited, Repr
open Atom
abbrev Xc := Atom.entry false
abbrev Qc := Atom.entry true
def charge : Atom → Int
  | unity => 0
  | entry _ i j => (degree i:Int) - degree j
def dual : Atom → Atom
  | unity => unity
  | entry q i j => entry q j i
structure Term where
  c : Int
  a : Atom
  b : Atom
abbrev Form := List Term

def mono (c : Int) (a b : Atom) : Form :=
  if c=0 ∨ charge a + charge b ≠ 0 then [] else [⟨c,a,b⟩]
def timesF (r : Int) (f : Form) : Form :=
  if r=0 then [] else f.map (fun t => { t with c := r*t.c })
def tsumF {α : Type} (l : List α) (f : α → Form) : Form := l.flatMap f
def loop (f : T3 → Form) : Form := f 0 ++ f 1 ++ f 2
def loop9 (f : T9 → Form) : Form := loop fun i => loop fun j => f (i,j)


/- TraceElim -/
def pivot (q : Bool) : T9 := if q then (1,1) else (0,0)
def removed (t : Atom) : Bool :=
  match t with
  | unity => false
  | entry q i j => decide (i=pivot q ∧ j=pivot q)
def extended (k : Nat) (q : Bool) : Int := if q then (k:Int) else 1
def loc3 : List T3 := [0,1,2]
def loc9 : List T9 := loc3.flatMap fun i => loc3.map fun j => (i,j)

def repl (k : Nat) (t : Atom) : List (Int × Atom) :=
  match t with
  | unity => [(1,unity)]
  | entry q i j =>
    if i=pivot q ∧ j=pivot q then
      (extended k q,unity)::loc9.map (fun l =>
        if l = pivot q then (0,unity) else (-1,entry q l l))
    else [(1,entry q i j)]


/- Layout -/
def storeBins : Array (Array Atom) := #[
  #[Atom.unity, Xc (0,1) (0,1), Xc (0,1) (1,0), Xc (0,2) (0,2), Xc (0,2) (2,0), Xc (1,0) (0,1), Xc (1,0) (1,0), Xc (1,1) (1,1), Xc (1,2) (1,2), Xc (1,2) (2,1), Xc (2,0) (0,2), Xc (2,0) (2,0), Xc (2,1) (1,2), Xc (2,1) (2,1), Xc (2,2) (2,2), Qc (0,0) (0,0), Qc (0,1) (0,1), Qc (0,1) (1,0), Qc (0,2) (0,2), Qc (0,2) (2,0), Qc (1,0) (0,1), Qc (1,0) (1,0), Qc (1,2) (1,2), Qc (1,2) (2,1), Qc (2,0) (0,2), Qc (2,0) (2,0), Qc (2,1) (1,2), Qc (2,1) (2,1), Qc (2,2) (2,2)],
  #[Xc (0,1) (0,0), Xc (1,0) (0,0), Xc (1,1) (0,1), Xc (1,1) (1,0), Xc (1,2) (0,2), Xc (1,2) (2,0), Xc (2,1) (0,2), Xc (2,1) (2,0), Qc (0,1) (0,0), Qc (1,0) (0,0), Qc (1,1) (0,1), Qc (1,1) (1,0), Qc (1,2) (0,2), Qc (1,2) (2,0), Qc (2,1) (0,2), Qc (2,1) (2,0)],
  #[Xc (1,1) (0,0), Qc (1,1) (0,0)],
  #[Xc (0,2) (1,1), Xc (2,0) (1,1), Qc (0,2) (1,1), Qc (2,0) (1,1)],
  #[Xc (0,2) (0,1), Xc (0,2) (1,0), Xc (1,2) (1,1), Xc (2,0) (0,1), Xc (2,0) (1,0), Xc (2,1) (1,1), Xc (2,2) (1,2), Xc (2,2) (2,1), Qc (0,2) (0,1), Qc (0,2) (1,0), Qc (1,2) (1,1), Qc (2,0) (0,1), Qc (2,0) (1,0), Qc (2,1) (1,1), Qc (2,2) (1,2), Qc (2,2) (2,1)],
  #[Xc (0,2) (0,0), Xc (1,2) (0,1), Xc (1,2) (1,0), Xc (2,0) (0,0), Xc (2,1) (0,1), Xc (2,1) (1,0), Xc (2,2) (0,2), Xc (2,2) (2,0), Qc (0,2) (0,0), Qc (1,2) (0,1), Qc (1,2) (1,0), Qc (2,0) (0,0), Qc (2,1) (0,1), Qc (2,1) (1,0), Qc (2,2) (0,2), Qc (2,2) (2,0)],
  #[Xc (1,2) (0,0), Xc (2,1) (0,0), Qc (1,2) (0,0), Qc (2,1) (0,0)],
  #[],
  #[Xc (2,2) (1,1), Qc (2,2) (1,1)],
  #[Xc (2,2) (0,1), Xc (2,2) (1,0), Qc (2,2) (0,1), Qc (2,2) (1,0)],
  #[Xc (2,2) (0,0), Qc (2,2) (0,0)]]
def number (i : T9) : Nat := i.1.val*3+i.2.val
def serial (q : Bool) (i j : T9) : Nat := ((if q then 9 else 0)+number i)*9+number j
def layout : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 4, 0, 0, 1, 5, 0, 6, 0, 0, 0, 0, 0, 0, 2, 0, 3, 7, 0, 0, 0, 0, 0, 1, 4, 2, 2, 8, 5, 9, 0, 3, 3, 10, 4, 1, 0, 11, 0, 0, 1, 4, 6, 5, 5, 12, 7, 13, 0, 0, 0, 6, 1, 0, 6, 7, 7, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 8, 16, 0, 17, 0, 0, 0, 0, 0, 8, 8, 18, 9, 2, 0, 19, 0, 0, 9, 20, 0, 21, 0, 0, 0, 0, 0, 1, 10, 0, 11, 0, 0, 0, 0, 0, 2, 9, 12, 10, 10, 22, 13, 23, 0, 11, 11, 24, 12, 3, 0, 25, 0, 0, 3, 12, 14, 13, 13, 26, 15, 27, 0, 1, 2, 14, 3, 1, 14, 15, 15, 28]
def position : Atom → Nat
  | .unity => 0
  | .entry q i j => layout[serial q i j]?.getD 0
def bins (b : Nat) := storeBins[b]?.getD #[]
def width (b : Nat) := (bins b).size
def atBin (b i : Nat) := (bins b)[i]?.getD Atom.unity


/- Sector -/
set_option maxHeartbeats 0 in
theorem bound_width : ∀ b : Fin 11, width b.val ≤ 32 := by decide +kernel

/- PosStep -/
abbrev ZMat (n : Nat) := Fin n → Fin n → Int
def rest {n : Nat} (A : ZMat (n+1)) : ZMat n := fun i j => A i.succ j.succ
def edge {n : Nat} (A : ZMat (n+1)) (i : Fin n) := A 0 i.succ
def shiftedZ (n : Nat) (i j : Fin n) (p a b c : Int) :=
  c + ((-a)*b)/p - if i=j then (n:Int) else 0
def step {n : Nat} (A : ZMat (n+1)) : ZMat n := fun i j =>
  shiftedZ n i j (A 0 0) (edge A i) (edge A j) (rest A i j)

/- Cells -/
abbrev Block := Fin 11
abbrev Px (b : Block) := Fin (width b.val)
abbrev Cell := Σ b : Block, Px b × Px b
abbrev Picture := Vector Int 11264
def address (x : Cell) : Fin 11264 :=
  ⟨1024 * x.1.val + 32 * x.2.1.val + x.2.2.val, by
    have h := bound_width x.1
    have hi := x.2.1.isLt
    have hj := x.2.2.isLt
    omega⟩
def black : Picture := Vector.replicate 11264 0
def item (v : Picture) (x : Cell) : Int := v[(address x).val]
def bump (v : Picture) (x : Cell) (a : Int) : Picture :=
    v.set (address x).val (item v x+a) (address x).isLt
abbrev Canvas := Cell → Int

/- Sparse -/
abbrev Ink := List (Int × Cell)
def place (d : Int) (a b : Atom) : Ink :=
  let m := (charge a).toNat
  if h : m < 11 ∧ position a < width m ∧ position b < width m then
    [(d,⟨⟨m,h.1⟩,⟨position a,h.2.1⟩,⟨position b,h.2.2⟩⟩)]
  else []
def front (d : Int) (a b : Atom) : Ink :=
  if charge a < 0 then place d (dual a) b else place d a (dual b)
def both (d : Int) (a b : Atom) : Ink :=
  if charge a=0 then front d a b ++ front d b a else front (2*d) a b
def paint (v : Picture) (r : Int) (l : Ink) : Picture :=
    l.foldl (fun A p => bump A p.2 (r*p.1)) v

/- ViewCheck -/
def asBlock (v : Canvas) (b : Block) : ZMat (width b.val) :=
  fun i j => v ⟨b,i,j⟩ + v ⟨b,j,i⟩
def combine (u : List (Int × Picture)) : Canvas :=
  fun i => (u.map fun p => p.1*item p.2 i).sum

/- Project -/
def dotInk (k : Nat) (t : Term) : Ink :=
  if charge t.a+charge t.b = 0 then
    (repl k t.a).flatMap fun p => (repl k t.b).flatMap fun q =>
      both (t.c*p.1*q.1) p.2 q.2
  else []
def project (k : Nat) (f : Form) : Ink := f.flatMap (dotInk k)
def brew (k : Nat) (f : Form) := paint black 1 (project k f)

/- Stable -/
abbrev Frozen (n : Nat) := Vector (Vector Int n) n
def solid {n : Nat} (A : ZMat n) : Frozen n :=
  Vector.ofFn fun i => Vector.ofFn fun j => if i ≤ j then A i j else 0
def fromSolid {n : Nat} (v : Frozen n) : ZMat n := fun i j =>
  if i ≤ j then v[i.val][j.val] else v[j.val][i.val]
def stable : (n : Nat) → Frozen n → Bool
  | 0, _ => true
  | d+1, v => decide (0 < fromSolid v 0 0) && stable d (solid (step (fromSolid v)))
def test (v : Canvas) : Bool :=
  (List.finRange 11).all fun b => stable (width b.val) (solid (asBlock v b))

/- Basics -/
def baseF (c : Int) := mono c unity unity
def traceF (q : Bool) : Form :=
  loop9 fun i => loop9 fun j => mono 1 (Xc i j) (entry q j i)
def projEq (i j : T9) : Form :=
  (loop9 fun m => mono 1 (Qc i m) (Qc m j)) ++ mono (-1) (Qc i j) unity
def commEq (i j : T9) : Form :=
  loop9 fun m => mono 1 (Xc i m) (Qc m j) ++ mono (-1) (Qc i m) (Xc m j)
def pairs9 : List (T9 × T9) := loc9.flatMap fun i => loc9.map fun j => (i,j)
def same := pairs9.filter fun p => decide (degree p.1=degree p.2)
def directions := same.filter fun p => decide (p.1≠p.2)
def projList := same.map fun p => projEq p.1 p.2
def commList := directions.map fun p => commEq p.1 p.2

def combo : List Int → List Form → Form
  | r::rs, f::fs => timesF r f ++ combo rs fs
  | _, _ => []


/- Defects -/
def ax (f : Bool) (i a : T3) : T9 := if f then (a,i) else (i,a)
def deficit (f : Bool) (i j : T3) : Form :=
  loop fun a => loop fun b =>
    let x := ax f i a
    let y := ax f j b
    mono 1 (Xc x x) (Xc y y) ++ mono (-1) (Xc x y) (Xc y x)
def lossList : List Form := loc9.map (fun p => deficit false p.1 p.2 ++ deficit true p.1 p.2)

/- GForm -/
def ptTag (i j : T9) := Xc (j.1,i.2) (i.1,j.2)
def lineG (b : Triple) : Form :=
  loop fun i => loop fun j => mono (b i*b j) (ptTag (i,i) (j,j)) unity
def quadG (b : Triple) : Form :=
  loop fun i => loop fun j => loop9 fun r =>
    mono (b i*b j) (ptTag (i,i) r) (ptTag r (j,j))
def specG (d l h : Int) (b : Triple) : Form :=
  timesF (d*(l+h)) (lineG b) ++ timesF (-(d^2)) (quadG b) ++ baseF (-l*h*dotZ b b)


end Wave.SOS
