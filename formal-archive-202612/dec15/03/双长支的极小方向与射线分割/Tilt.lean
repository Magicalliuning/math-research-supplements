import Mathlib.Data.Nat.Basic
namespace Tilt
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
def S : Int := 1000000000
structure F where
 c : Int
 u : Int := 0
 v : Int := 0
 e : Int := 0
 deriving Repr
def ab (n : Int) := if n < 0 then -n else n
def rad (a : F) := ab a.u + ab a.v + a.e
def add (a b : F) : F := ⟨a.c+b.c,a.u+b.u,a.v+b.v,a.e+b.e⟩
def sub (a b : F) : F := ⟨a.c-b.c,a.u-b.u,a.v-b.v,a.e+b.e⟩
def mul (a b : F) : F :=
 ⟨a.c*b.c/S,(a.u*b.c+a.c*b.u)/S,(a.v*b.c+a.c*b.v)/S,
 (ab a.c*b.e+ab b.c*a.e+rad a*rad b)/S+4⟩
instance : Add F := ⟨add⟩
instance : Sub F := ⟨sub⟩
instance : Mul F := ⟨mul⟩
def pos (a : F) := decide (a.c > rad a)
def times (n : Int) (a : F) : F := ⟨n*a.c,n*a.u,n*a.v,ab n*a.e⟩
def divide (a : F) (n : Int) : F := ⟨a.c/n,a.u/n,a.v/n,a.e/n+4⟩
def one : F := ⟨S,0,0,0⟩
def sc (n : Int) : F := ⟨n*(S/1000),0,0,0⟩
def geom (x : F) :=
 let q := x*x
 let a := times 10 q - one - times 5 (q*q)
 let b := x*(times 5 one - times 10 q + q*q)
 (a,b)
def rows : List (Nat × Nat) :=
 [(170,1020),(160,940),(145,850),(120,770),(95,650),(55,510)]
def row (x : F) (i : Nat) :=
 let h : Int := i
 let M : Int := 1000
 let t := one + sc h*x
 let t2 := t*t
 let t5 := t2*t2*t
 let B := 5*h*M^4-10*h^3*M^2+h^5
 let J := (M^4-10*h^2*M^2+5*h^4)*M
 (divide (times (M^5) t5) B,divide (times J one) B)
def test (A x : F) : Bool := Id.run do
 let (a,b) := geom x
 let b2 := b*b
 let D := A-a
 let T := a*D-b2
 let lo := times (-1) (divide b 4)
 if pos (lo-T) then return true
 let L := a + sc 1800*D
 let hiP := A*b2+L*T
 let loP := A*(b2-sc 110*b*(T-lo))+L*lo
 if !(pos hiP && pos loP && pos D) then return false
 let A2 := A*A
 let a2 := a*a
 let mut r := divide (A2*(times 27 (A2*(A+a))+times 9 (A*a2)+a*a2)) 27
 let mut y := sc 0
 let mut w := sc 0
 let dz := divide (times 3 one-a) 18
 for ((h,m),i) in rows.zipIdx do
   let (I,v) := row x h
   let z := one - times (6-(i:Int)) dz
   let G := z+dz
   let U := dz*(G+z)
   let GG := G*G
   let zz := z*z
   let V := dz*(GG+G*z+zz)
   let J := times 4 (A*V)+times 3 (U*(GG+zz))
   let K := times 6 (A2*U)+times 4 (A*V)
   let f := J+K
   let H := I*K-A*v*J
   let X := sc (m:Int)
   r := r-D*(X*X*f)
   let coef := times 2 (A*(A-X*D))
   y := y+coef*H
   w := w+coef*(sc 1800*f-J)
 let base := y*b
 return pos (r*hiP-base-w*T) && pos (r*loP-base-w*lo)
def box (l h m r : Nat) :=
 test ⟨((l:Int)+h)*5000, ((h:Int)-l)*5000,0,0⟩
      ⟨((m:Int)+r)*5000,0,((r:Int)-m)*5000,0⟩
def cut (l h m r : Nat) : Bool := decide (h-l > 4*(r-m))

def tree (l h m r : Nat) : Nat → Bool
 | 0 => false
 | n+1 => if box l h m r then true else
   let a := (l+h)/2
   let b := (m+r)/2
   if cut l h m r then tree l a m r n && tree a h m r n
   else tree l h m b n && tree l h b r n
theorem cover {α : Type} [LinearOrder α] (f : Nat → α) (x y : α)
    (n : Nat) {l h m r : Nat} (ok : tree l h m r n = true)
    (hl : f l ≤ x) (hh : x ≤ f h) (hm : f m ≤ y) (hr : y ≤ f r) :
    ∃ L H M R, f L ≤ x ∧ x ≤ f H ∧ f M ≤ y ∧ y ≤ f R ∧ box L H M R = true := by
  induction n generalizing l h m r with
  | zero => simp [tree] at ok
  | succ n ih =>
    by_cases h0 : box l h m r = true
    · exact ⟨l,h,m,r,hl,hh,hm,hr,h0⟩
    by_cases hf : cut l h m r
    · simp [tree,h0,hf] at ok
      rcases le_total x (f ((l+h)/2)) with h1|h1
      · exact ih ok.1 hl h1 hm hr
      · exact ih ok.2 h1 hh hm hr
    · simp [tree,h0,hf] at ok
      rcases le_total y (f ((m+r)/2)) with h1|h1
      · exact ih ok.1 hl hh hm h1
      · exact ih ok.2 hl hh h1 hr

theorem core : tree 237000 250000 46000 66500 20 = true := by decide +kernel
#print axioms cover
#print axioms core
def cap (l h : Nat) :=
 let x : F := ⟨((l:Int)+h)*5000, ((h:Int)-l)*5000,0,0⟩
 let (a,b) := geom x
 let r := (a*a+b*b) - divide (times 5 a) 2
 pos (r+divide b 4) && ((46000 ≤ l && h ≤ 66500) || pos (r-divide b 4))
def bd (l h : Nat) : Nat → Bool
 | 0 => false
 | n+1 => if cap l h then true else
   let z := (l+h)/2
   bd l z n && bd z h n

theorem rangeBox : bd 30000 46000 16 && bd 46000 66500 16 && bd 66500 72700 16 := by decide +kernel
theorem cover1 {α : Type} [LinearOrder α] (f : Nat → α) (x : α)
    (n : Nat) {l h : Nat} (ok : bd l h n = true) (hl : f l ≤ x) (hh : x ≤ f h) :
    ∃ L H, f L ≤ x ∧ x ≤ f H ∧ cap L H = true := by
  induction n generalizing l h with
  | zero => simp [bd] at ok
  | succ n ih =>
    by_cases h0 : cap l h = true
    · exact ⟨l,h,hl,hh,h0⟩
    simp [bd,h0] at ok
    rcases le_total x (f ((l+h)/2)) with h1|h1
    · exact ih ok.1 hl h1
    · exact ih ok.2 h1 hh
def angular (row : (Nat × Nat) × (Nat × Nat)) : Bool :=
  let ((i,j),(u,v)) := row
  let m := 1000
  let C := (m^4+5*i^4-10*i^2*m^2)*m
  let B := 5*i*m^4+i^5-10*i^3*m^2
  let D := (m^2+i^2)^5
  let f := 20*u^3*m^2-16*u^5-5*u*m^4
  let g := 3*v*m^2-4*v^3
  let P := (m^2+460*i)^5
  decide (55 ≤ i ∧ i ≤ 170 ∧ j ≤ 1020 ∧ 810 < u ∧ u ≤ m ∧ 500 < v ∧ v ≤ m ∧
    f ≤ 975*m^4 ∧ f^2*D ≤ (m^4*(977*C+200*B))^2 ∧
    g^2*D ≤ (m^2*(894*C-95*B))^2 ∧
    (5*u^5)^2*D ≤ (2*P)^2 ∧ (2796*v^3*m)^2*D ≤ P^2 ∧
    20*P ≥ m^5*(20*C+11*B))
theorem angles : (rows.zip [(880,770),(877,760),(870,750),(860,725),(850,700),(840,670)]).all angular = true := by decide +kernel
theorem endpoints :
 let m := 1000
 let a := 10*665^2*m^2-m^4-5*665^4
 let b := 5*665*m^4+665^5-10*665^3*m^2
 let N := (m^2+665^2)^5
 4*N < 25*m^10 ∧ (m^2*a)^2 > 977^2*N ∧ (975*b)^2 > 200^2*N ∧
   894^2*5 < 4*m^2 ∧ 2796^2*4 > 3125*m^2/100 ∧
   95^2*5*64^2 > (2*27*250)^2 ∧
   250^2*27^2 < 212^2*32^2 ∧ 975^2+212^2 < m^2 ∧
   (1150^2+250^2)*27^2 < (32*m)^2 ∧
   460^2*10*m^2 > m^4+5*460^4 ∧
   102*(2500*m^3-(10*460^2*m^2-m^4-5*460^4)) < 100*(2500*m^3)
 := by decide +kernel
#print axioms rangeBox
#print axioms cover1
#print axioms angles
#print axioms endpoints
end Tilt
