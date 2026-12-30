import Std

namespace Check128
-- Packed polynomials. Each pair of bits is a + b*w.
def deg (f : Nat) : Nat := f.log2 / 2
def scale (c f : Nat) : Nat :=
  let mask := ((1 <<< (2*(deg f+1))) - 1)/3
  let a := f &&& mask
  let b := (f >>> 1) &&& mask
  let wf := b ^^^ ((a ^^^ b) <<< 1)
  match c with
  | 0 => 0
  | 1 => f
  | 2 => wf
  | _ => f ^^^ wf
def mono (c n : Nat) := c <<< (2*n)
def mul (f g : Nat) : Nat := Id.run do
  let mut out := 0
  for i in [:deg f+1] do
    out := out ^^^ mono (scale ((f >>> (2*i)) &&& 3) g) i
  return out
def lc (f : Nat) := f >>> (2 * deg f)
def monic (f : Nat) := scale (if lc f ≥ 2 then 5-lc f else lc f) f
def rem4 (f g : Nat) : Nat := Id.run do
  let p := monic g
  let mut r := f
  for _ in [:deg f+1] do
    if r == 0 || deg r < deg p then break
    r := r ^^^ mono (scale (lc r) p) (deg r - deg p)
  return r
def gcd4 (f g : Nat) : Nat := Id.run do
  let mut a := f
  let mut b := g
  for _ in [:deg g+2] do
    if b == 0 then break
    let r := rem4 a b
    a := b
    b := r
  return monic a
def composeMod (p q f : Nat) : Nat := Id.run do
  let mut out := 0
  for i in [:deg p+1] do
    out := rem4 (mul out q) f ^^^ ((p >>> (2*(deg p-i))) &&& 3)
  return out
-- f = X * B(X) includes the zero direction.
def B := mono 1 32 ^^^ mono 1 31 ^^^ mono 1 30 ^^^ mono 3 28 ^^^ 2
def f := mono B 1
def L := mono 1 5 ^^^ mono 1 1
def J (c : Nat) := mono 1 9 ^^^ mono 2 1 ^^^ c
def p : Nat := 34662627861053996024
def q0 : Nat := 20987234355808039991
def q1 : Nat := 20782018387648994831
def certificate : List Nat :=
 [composeMod p L f, composeMod q0 (J 2) f, composeMod q1 (J 1) f,
  gcd4 p q0, gcd4 p q1, gcd4 f (L ^^^ 1), gcd4 f ((J 2) ^^^ 1), gcd4 f ((J 1) ^^^ 1)]

-- A negative control for an altered annihilator and basic field arithmetic.
def checkAll : Bool :=
  certificate == [0,0,0,5,5,7,5,28] &&
  composeMod (p ^^^ 1) L f == 1 && scale 2 2 == 3 && scale 3 2 == 1 &&
  gcd4 0 f == f && deg f == 33 && monic B == B

#eval certificate
#eval if checkAll then "ROOT-CERT-128-PASS" else "FAIL"
end Check128


namespace LongDivision
-- Coefficients are stored separately from degree zero upwards.
abbrev Poly := Array Nat
def times (a b : Nat) := (#[#[0,0,0,0],#[0,1,2,3],#[0,2,3,1],#[0,3,1,2]])[a]![b]!
def trim (a : Poly) : Poly := Id.run do
  let mut t := a
  for _ in [:a.size] do
    if t.back? == some 0 then t := t.pop else break
  return t
def decode (n : Nat) : Poly := trim ((Array.range 34).map fun i => n / (4^i) % 4)
def plus (a b : Poly) : Poly :=
  trim ((Array.range (max a.size b.size)).map fun i => (a[i]?.getD 0) ^^^ (b[i]?.getD 0))
def prod (a b : Poly) : Poly := Id.run do
  let mut t := Array.replicate (a.size+b.size) 0
  for i in [:a.size] do
    for j in [:b.size] do
      t := t.set! (i+j) (t[i+j]! ^^^ times a[i]! b[j]!)
  return trim t
def monic (a : Poly) : Poly := a.map (times (times (a.back?.getD 0) (a.back?.getD 0)))
def remainder (a b : Poly) : Poly := Id.run do
  let j := monic b
  let mut t := a
  for _ in [:a.size] do
    if t.size < j.size || j.isEmpty then break
    t := plus t ((Array.replicate (t.size-j.size) 0) ++ j.map (times t.back!))
  return t
def gcdP (a b : Poly) : Poly := Id.run do
  let mut x := a
  let mut y := b
  for _ in [:b.size+1] do
    if y.isEmpty then break
    let z := remainder x y
    x := y
    y := z
  return monic x
def sparse (terms : List (Nat × Nat)) : Poly := Id.run do
  let mut s : Poly := Array.replicate 34 0
  for (k,c) in terms do s := s.set! k c
  return trim s
def f := sparse [(33,1),(32,1),(31,1),(29,3),(1,2)]
def l := sparse [(5,1),(1,1)]
def j (c : Nat) := sparse [(9,1),(1,2),(0,c)]
def comp (p q : Poly) : Poly := Id.run do
  let mut x : Poly := #[]
  let mut y : Poly := #[1]
  for a in p do
    x := plus x (y.map (times a))
    y := remainder (prod y q) f
  return x
def p := decode 34662627861053996024
def q0 := decode 20987234355808039991
def q1 := decode 20782018387648994831
def table : List Poly :=
  [comp p l,comp q0 (j 2),comp q1 (j 1), gcdP p q0,gcdP p q1,
   gcdP f (plus l #[1]), gcdP f (plus (j 2) #[1]), gcdP f (plus (j 1) #[1])]
#eval table
#eval if table == [#[],#[],#[],#[1,1],#[1,1],#[3,1],#[1,1],#[0,3,1]]
  then "LONG-DIVISION-PASS" else "FAIL"
end LongDivision
