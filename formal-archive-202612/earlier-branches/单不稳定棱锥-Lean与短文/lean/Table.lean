import Std
namespace Pyramid.Kernel
def D : Int := 1000000000
structure Ray where
  lo : Int
  hi : Int
  sn : Int
  tl : Int
  tu : Int
abbrev Row := Option (Int × Int)
def lower (r : Ray) : Int := max 333333333 r.lo
def sq (a : Int) := a*a
def cube (a : Int) := a*a*a

/-- lo, hi and sn are outward bounds on the signed cosine and sine.
tl uses hi and tu uses the positive clipped lower endpoint. -/
def rayOK (r : Ray) (x y z : Int) : Bool :=
  let l := lower r
  decide (0 < z) && decide (-D ≤ r.lo) && decide (r.lo ≤ r.hi) && decide (r.hi ≤ D) &&
  decide (r.lo*z ≤ x*D) && decide (x*D ≤ r.hi*z) &&
  decide (y*D ≤ r.sn*z) && decide (0 ≤ r.sn) &&
  decide (0 ≤ r.tl) && decide (0 ≤ r.tu) &&
  (decide (3*r.hi < D) || decide (sq (r.tl*r.hi) ≤ (sq D - sq r.hi)*sq D)) &&
  decide ((sq D - sq l)*sq D ≤ sq (r.tu*l))

def raysOK : List Ray → Int → Int → Int → Bool
  | [], _, _, _ => false
  | r::rs, x,y,z =>
    if y < 0 then rs.isEmpty && decide (x < 0) && rayOK r (-1) 0 1
    else rayOK r x y z &&
      raysOK rs (14399*x-240*y) (240*x+14399*y) (14401*z)

/-- Raw comparisons, with positive denominators cleared. q is the
interpolated old numerator in units D^2 and w the new bracket in
units D*e. The cosine denominator e is common to the two knots. -/
def knotOK (l r tl tu e q w dest : Int) : Bool :=
  let u := cube (if 0 ≤ q then l else r)
  let t := if 0 ≤ w then tu else tl
  decide (q*cube D*e+w*t*u ≤ dest*D*e*u)

def pairOK (L R : Ray) (C c : Int) (old dest : Row) : Bool :=
  match old with
  | none => true
  | some (p,q) =>
    if 3*R.hi < D then true else
    match dest with
    | none => false
    | some (a,b) =>
      let l := lower L
      let r := R.hi
      let e := if 0 ≤ c then r else l
      knotOK l r R.tl L.tu e (p*D) (-C*e-c*D) a &&
      knotOK l r R.tl L.tu e (p*(D-r)+q*r) ((D-C)*e-c*D) b

/-- The preceding rows are visited in reverse order from i to 0.
L,R are consumed by turn offset, starting at offset zero. -/
def walk (C : Int) (dest : Row) : List (Int × Row) → List Ray → List Ray → Bool
  | [], _, _ => true
  | (c,p)::ps, l::ls, r::rs =>
      pairOK l r C c p dest && walk C dest ps ls rs
  | _, _, _ => false

def visit (first : Bool) (ls rs : List Ray) :
    List Ray → List Row → List Row → List (Int × Row) → Bool
  | [_], [], _, _ => true
  | _::b::bs, v::vs, old, prev =>
      let rows := ((if first then D else b.lo),old.headD none)::prev
      walk b.lo v rows ls rs && visit first ls rs (b::bs) vs old.tail rows
  | _, _, _, _ => false

def layerOK (first : Bool) (g : List Ray) (old out : List Row) : Bool :=
  match g with
  | [] => false
  | r::rs => visit first rs (if first then g else r::g) g out old []

def terminalOK : List Ray → List Row → Bool
  | [_], [] => true
  | a::b::bs, v::vs =>
      let Z := -b.lo
      (match v with
       | none => true
       | some (p,q) =>
          decide (3*Z < D) || (decide (a.hi < 0) &&
             decide (20*((p*(D-Z)+q*Z)*D+3*Z*Z*a.sn) ≤ -cube D))) &&
      terminalOK (b::bs) vs
  | _, _ => false

end Pyramid.Kernel
