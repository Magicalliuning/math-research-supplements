import Std
-- Fixed interpolation in (Z/8)[z]/(1+z+z^2).
-- Key 12*b+a stands for u^a*x^b. Terms of degree > 10 are dropped.
-- This uses #eval for exact arithmetic, not a kernel proof of the family.
namespace ContactTable
abbrev W := Int × Int
def add (x y : W) : W := (x.1+y.1,x.2+y.2)
def mul (x y : W) : W := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def r (x : W) (n : Int) : W := (x.1%n,x.2%n)
def w (n : Nat) : W := match n % 3 with
  | 0 => (1,0)
  | 1 => (0,1)
  | _ => (-1,-1)
def bin (n k : Nat) : Nat := Id.run do
  let mut b := 1
  for i in [:k] do b := b*(n-i)/(i+1)
  return b
def rows := [1,4,8,10,16,18,22,25,128,145,147,149,151]
def weight (e : Nat) : Int := match e with
  | 1 |22|25 |145 |147 => 4
  | 4|8|16|128 => 1
  | 10|18 => 2
  | _ => 8
abbrev T := List (Nat × W)
def plus (p q : T) : T := Id.run do
  let mut result := p
  for (d,v) in q do
    let y := r (add v ((result.lookup d).getD (0,0))) 8
    result := result.filter (fun j => j.1 != d)
    if y ≠ (0,0) then result := (d,y) :: result
  return result

def prod (p q : T) : T := Id.run do
  let mut result : T := []
  for (i,v) in p do
    for (j,h) in q do
      if i%12+j%12+i/12+j/12 ≤ 10 then
        result := plus result [(i+j,mul v h)]
  return result

def scalar (v : Int) (p : T) := prod [(0,(v,0))] p

def zp (k : Nat) (inverse : Bool := false) : T :=
  (List.range 11).map fun j =>
    let b : Int := if inverse then (if j==0 then 1 else bin (k+j-1) j)*(-1)^j else bin k j
    (j, mul (b%8,0) (w (if inverse then 300-k else k)))

-- Keep terms of valuation at most k/4, where both variables have value 1/4.
def cut (p : T) (k : Nat) : List (Nat × Int × Int) := Id.run do
  let mut out := []
  for (i,h) in p.mergeSort (fun i j => i.1 ≤ j.1) do
    let d := i%12+i/12
    if d ≤ k then
      let a := r h (2^((k-d)/4+1))
      if a ≠ (0,0) then out := (i,a.1,a.2)::out
  return out.reverse

def run (use25 : Bool) := Id.run do
  let mut a : List (Nat × T) := [(0,[(0,(1,0))])]
  let mut f : T := [(0,(1,0))]
  let mut g : T := [(0,(1,0))]
  let mut out := []
  for e in rows do
    if e == 25 && !use25 then continue
    let mut u : T := []
    for (i,b) in a do
      let power := if [4,8,145].contains e then zp (e-i) else if e==18 then [(12*(e-i),(1,0))] else [(0,(1,0))]
      u := plus u (scalar (-(bin e i : Int)) (prod power b))
    a := (e,u)::a
    let coeff : Int := if e == 128 then 1 else if e > 128 then bin 28 (e-128) else bin 28 e
    if coeff % (2*weight e) != weight e then return ([],[],[])
    let c := scalar coeff u
    f := plus f c
    g := plus g (prod c (zp e true))
    if e ≥ 145 then out := (e,cut (scalar (coeff/weight e) u) (if e==145 || e==149 then 4 else 6))::out
  return (out.reverse,cut f 10,cut g 10)

abbrev Terms := List (Nat × Int × Int)
def edge : List (Nat × Terms) :=
  [(145, [(0,3,2)]), (147, [(0,3,0),(1,2,2),(24,3,2)]),
   (149, [(0,1,3),(4,0,1)]),
   (151, [(0,3,1),(1,2,2),(2,0,2),(4,0,1),(24,3,2)])]
def f : Terms := [(1,4,4),(2,0,2),(4,2,3),(8,1,1),(24,2,4)]
def g : Terms := [(4,2,0),(6,2,0),(24,2,0),(26,2,0),(28,2,0)]
def check : String :=
  if run false == (edge,(0,6,4)::f,(0,4,0)::(1,4,4)::(2,2,0)::g) &&
     run true == (edge,(0,6,0)::f,(1,0,4)::(2,6,0)::g) &&
     run false != run true then "CONTACT-TABLE-PASS" else "FAIL"
#eval run false
#eval run true
#eval check
end ContactTable
