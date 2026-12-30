import Forms
namespace Block

abbrev Rows := List (List ℤ)
structure Gram where
  free : Rows
  parts : List Rows

def weighted (basis1 : List Pack) : List Pack → List Rows → Pack
  | g::gs, r::rs => g*squares r basis1 + weighted basis1 gs rs
  | _, _ => C 0

def pay (y v aa bb ab D t : Pack) (i k : ℕ) : List Pack :=
  [C 3000*D,C 3000*(D+v-y),
   C 3000*(if i < k then ab-bb else if k < i then ab-aa else bb-ab),
   C 3000*(if i=k then aa-ab else C 0),
   C 3000*(if i=k then C 3*D-v+y else C 0),
   C 3000*(C 1-aa),C 3000*(C 1-bb),C 3*t-C 1000,C 6000-C 3*t]

def energy (a b u v w : Pack) (gs : List Pack) (r : Gram) : Pack :=
  let p := [C 1,a,b,u,v,w]
  C 3000*squares r.free (basis (C 1) 2 p) + weighted p gs r.parts

def Q : ℤ := 1000000000000000000
def W : ℤ := 1000000000
def reserved : ℕ := 1500000000000000000000000000

def proj (z : ℤ) (a b : Pack) := C 1000*a+C z*b
def raw (k i : ℕ) (z : ℤ) (hit : Bool) (s f : List ℤ) (r : Gram)
    (a b u v w : Pack) : Pack :=
  let t := if hit then proj z u v else C 1000 + C 1000*w
  let D := a*v-b*u
  let g := pay b v (a*a+b*b) (u*u+v*v) (a*u+b*v) D t i k
  C 3*(message s a b t - message f u v t)
    - C (3*W*Q)*(D*(proj z a b+proj z u v+t)) - C W*energy a b u v w g r

def residual (k i : ℕ) (z : ℤ) (hit : Bool) (s f : List ℤ) (r : Gram) :=
  raw k i z hit s f r
    (if i=0 then C (-1) else var 1) (if i=0 then C 0 else var 17)
    (if i=13 then C (-1) else var 70) (if i=13 then C 0 else var 95) (var 100)

def check (p : Pack) : Bool := decide (p.w < half) && decide (scan 401 p.n ≤ reserved)

noncomputable section

end
end Block
