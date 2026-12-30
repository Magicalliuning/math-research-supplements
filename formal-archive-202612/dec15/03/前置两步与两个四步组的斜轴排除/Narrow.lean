import Mathlib.Data.Nat.Sqrt
namespace Narrow
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
def S : Nat := 1000000
def up (a b : Nat) := (a+b-1)/b
def av (x : Nat) := 10*x^2*S^2-S^4-5*x^4
def bv (x : Nat) := 5*x*S^4+x^5-10*x^3*S^2
def A (x : Nat) := av x/S^3
def B (x : Nat) := bv x/S^4
def hs : List Nat := [10,20,30,40,50,65,80,100,125,155,180]
structure Line where
  r : Nat
  l : Nat
  v : Nat
def row (weak : Bool) (U x y h : Nat) : Line :=
  let g := h*1000
  let G := bv g
  let v := (S^4+5*g^4-10*g^2*S^2)*S^2/G
  let L := up ((S^2+x*g)^5) (S^4*G)
  let D := 309017*S+951057*x+up (g*(951057*S-309016*x)) S
  let R := up ((max (S^2+y*g) D)^5) (S^4*G)
  if weak then
    let a := up (L*U) 2885430
    ⟨a,a,v⟩
  else ⟨R,max L R,v⟩

def ok (a b A B d z : Nat) (vs : List Line) : Nat :=
  let p := A*b+a*B+(B+b)*z
  let H := vs.foldl (fun w i => min w (i.r*S-i.v*z)) (10*S*S)
  z*(p-up (d*H) S)^2
def debit (a b A B d p z Z : Nat) (vs : List Line) : Nat :=
  let c := A*b+a*B+(B+b)*Z
  vs.foldl (fun w i =>
    let R := i.r*S-i.v*z
    let L := i.l*S-i.v*z
    if i.v < 1300000 || d*(i.r*S-i.v*(2331000/3)) > S*p then w else
      min w (up (R+L) S * (2*c+d*(i.l-i.r)))) (1000*S^3)
def check (weak : Bool) (l h m r : Nat) : Bool := Id.run do
  let u := if weak then l else A l
  let U := if weak then h else A h+1
  let v := if weak then 0 else B h
  let V := if weak then 0 else B l+1
  let a := A m
  let b := B r
  let f := A r+1
  let g := B m+1
  let d := U-a
  if b*(v+b) > f*d || (!weak && h < m) then return true
  if weak then
    if m > 694000 then return true
  else if (u*a - V*g)^2*10000^2 > 9928^2*(U^2+V^2)*(f^2+g^2) then return true
  let x := if weak then 726543 else h
  let vs := hs.map (row weak U x r)
  if !(vs.all (fun i => decide (i.v+400000 ≤ i.r))) then return false
  if !(vs.any (fun i => decide (i.r ≤ 10*S))) then return false
  let n := 5
  let mut yes := 0
  let mut no := 0
  for i in [0:n] do
    let k := 2*i+1
    let z := ((2*n-k)*a+k*u)/(6*n)
    yes := yes+ok a b u v d z vs
    let w := ((2*n-k)*u+k*3*S)/(6*n)
    let W := up ((2*n-k)*U+k*3*S) (6*n)
    let Z := W+up ((3*S-u)^2) (108*n^2*w)
    let p := u*b+a*v+(v+b)*(u/3)
    let M := debit f g U V d p w Z vs
    if M ≥ 1000*S^3 then return false
    no := no+(3*S-u)*w.succ*M
  return decide (no < yes)


def cut (w : Bool) (l h m r : Nat) : Bool := decide (h-l > (r-m)*(if w then 6 else 1)/2)
def tree (w : Bool) (l h m r : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    if check w l h m r then true else
    let a := (l+h)/2
    let b := (m+r)/2
    if cut w l h m r then tree w l a m r k && tree w a h m r k
    else tree w l h m b k && tree w l h b r k

theorem cover {α : Type} [LinearOrder α] (f : Nat → α) (x y : α)
    (w : Bool) (n : Nat) {l h m r : Nat} (ok : tree w l h m r n = true)
    (hl : f l ≤ x) (hh : x ≤ f h) (hm : f m ≤ y) (hr : y ≤ f r) :
    ∃ L H M R, f L ≤ x ∧ x ≤ f H ∧ f M ≤ y ∧ y ≤ f R ∧ check w L H M R = true := by
  induction n generalizing l h m r with
  | zero => simp [tree] at ok
  | succ n ih =>
    by_cases h0 : check w l h m r = true
    · exact ⟨l,h,m,r,hl,hh,hm,hr,h0⟩
    by_cases hf : cut w l h m r
    · simp [tree,h0,hf] at ok
      rcases le_total x (f ((l+h)/2)) with h1|h1
      · exact ih ok.1 hl h1 hm hr
      · exact ih ok.2 h1 hh hm hr
    · simp [tree,h0,hf] at ok
      rcases le_total y (f ((m+r)/2)) with h1|h1
      · exact ih ok.1 hl hh hm h1
      · exact ih ok.2 hl hh h1 hr
theorem weakBox : tree true 2885430 3000000 450000 710000 20 = true := by decide +kernel
#print axioms weakBox
#print axioms cover

def normSq (x : Nat) := (S^2+x^2)^5
theorem endpoints :
    (4*309016+S)^2 < 5*S^2 ∧ 5*S^2 < (4*309017+S)^2 ∧
    309016^2+951057^2 > S^2 ∧
    10*726542^3*S^2 < 5*726542*S^4+726542^5 ∧
    10*726543^3*S^2 > 5*726543*S^4+726543^5 ∧
    2885430*S^3 < av 726542 ∧ av 726543 < 3*S^4 ∧
    2331*S^4 < 1000*av 650000 ∧ 27*av 650000 < 64*S^4 ∧
    10*bv 650000 < 3*av 650000*S ∧
    4*(av 450000*S)^2 < 3*normSq 450000 ∧
    3*av 450000*S^6 < normSq 450000 ∧
    10000*(bv 710000)^2 < 36*normSq 710000 ∧
    (10000*av 694000*S)^2 > 9928^2*normSq 694000 ∧
    6*450000^2*S^2 > S^4+450000^4 ∧
    10*195000^2 < S^2 ∧
    hs.all (fun k => decide (0 < k ∧ k ≤ 195)) = true := by decide +kernel
#print axioms endpoints

theorem core : tree false 650000 726543 450000 710000 22 = true := by decide +kernel
#print axioms core
end Narrow
