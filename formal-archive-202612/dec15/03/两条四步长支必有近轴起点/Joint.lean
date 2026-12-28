import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Nat.Sqrt
namespace Joint
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096
def S : Nat := 100000
def a5 (x : Nat) := 10*x^2*S^3-S^5-5*x^4*S
def b5 (x : Nat) := 5*x*S^4+x^5-10*x^3*S^2
def a6 (x : Nat) := a5 x * S + x*b5 x
def top (B x : Nat) : Int :=
  let b := (b5 x : Int)
  (S*((a5 x:Int)*B*S^5 - 1000*((S:Int)^2+(x:Int)^2)^5)) / (b*B*S^5) + 1
def fee (B l h : Nat) : Int := Id.run do
 let c : Int := min 22400 (min (h/3+1) (15000*S/l+1))
 if 1000*a6 l ≥ B*S^6 then return min c (top B l)
 if 1000*a6 h ≤ B*S^6 then return min c (top B h)
 return min c (1000*((a5 h:Int)*h-b5 h*S)/(B*S^5)+1)

def zeroZ (A x : Nat) : Nat := Id.run do
 if x < 46000 then return 72000
 let a := a5 x
 let L := S^5
 return min (A*S/3000) (S*(5*a^3+15*a^2*L+45*a*L^2+27*L^3)/(2*L*(11*a^2+33*a*L+18*L^2)))
def g (t : Nat) := Nat.sqrt ((3*S-t)*(S+t)^3) / S
def A5 (x : Nat) := a5 x / S^4
def g5 (x : Nat) := g (A5 x)
def Dsafe (A x : Nat) (up : Bool) : Int :=
 let u := g5 x
 let v := g (A*100)
 let a := A5 x
 let c : Int := if up then ((u:Int)+10-v) else ((u:Int)-10-v)
 if up then c*S/(if c≥0 then A*100-a-1 else A*100-a:Nat)+1
 else c*S/(if c≥0 then A*100-a else A*100-a-1:Nat)
def F (A x : Nat) (up : Bool) : Int :=
 let d := Dsafe A x up
 (g5 x:Int) + (if up then (11:Int) else (-10:Int)) +
   (d*(A5 x + (if (up && decide (d≥0)) || (!up && decide (d<0)) then 1 else 0) : Nat))/S
def arm (A B l h : Nat) : Int × Int := Id.run do
 let zl := zeroZ A l
 let zh := zeroZ A h + 1
 let small := min (b5 l) (b5 h)/S^4
 let large := if l ≥ 41500 then b5 l/S^4+1 else 138000
 let r := 13000
 let z := max ((S^2+r*h)^5/S^9+1) (max 130000 (B*444/10)+2+192*(b5 r)*large/(5000*S^5))
 let w : Nat := (z*S^5-(S^5-10*r^2*S^3+5*r^4*S)*zl)/(b5 r)+1
 let u := (g5 l+10)*S/(A5 l+zl)+1
 let v := (g5 h-10)*S/(A5 h+1+zh)
 let Dm := Dsafe A l false
 let delta := (small:Int)-w
 let cost := Dm * (if Dm<0 then large else small : Nat) + delta*(if delta<0 then u else v : Nat)
 let loss : Int := ((w-small/5)*u:Nat)
 return (cost,loss)
def box (A B l h r s : Nat) : Bool := Id.run do
 if s<l then return true
 let e := fee B l h
 let f := fee B r s
 if e+f<0 then return true
 let m := min 34500 (S*(e+f).toNat/(2*l)+1)
 let p := arm A B l h
 let q := arm A B r s
 let j := max 0 (F A r false - F A h true)
 let k := F A s true - F A l false
 let cmp := fun (w : Nat) =>
   let Q : Int := S*e-(w:Int)*l
   let H : Int := max (max 0 k*Q) (j*Q)
   decide (2*((S-(w:Int))*(p.1+q.1)-H) > w*(p.2+q.2))
 return cmp 0 && cmp m
def cover (A B : Nat) (l h r s : Nat) : Nat → Bool
 | 0 => false
 | n+1 => box A B l h r s ||
    (if h-l≥s-r then cover A B l ((l+h)/2) r s n && cover A B ((l+h)/2) h r s n
     else cover A B l h r ((r+s)/2) n && cover A B l h ((r+s)/2) s n)
def check (A B : Nat) := cover A B 37500 66000 45000 66000 23
theorem enclose {α : Type} [LinearOrder α] (A B : Nat) (f : Nat → α)
    (x y : α) {l h r s : Nat} (k : Nat)
    (ok : cover A B l h r s k = true) (hl : f l ≤ x) (hh : x ≤ f h)
    (hr : f r ≤ y) (hs : y ≤ f s) :
    ∃ L H R U, f L ≤ x ∧ x ≤ f H ∧ f R ≤ y ∧ y ≤ f U ∧ box A B L H R U = true := by
  induction k generalizing l h r s with
  | zero => simp [cover] at ok
  | succ k ih =>
    by_cases h0 : box A B l h r s = true
    · exact ⟨l,h,r,s,hl,hh,hr,hs,h0⟩
    · by_cases cut : h-l ≥ s-r
      · simp [cover,h0,cut] at ok
        rcases le_total x (f ((l+h)/2)) with h1|h1
        · exact ih ok.1 hl h1 hr hs
        · exact ih ok.2 h1 hh hr hs
      · simp [cover,h0,cut] at ok
        rcases le_total y (f ((r+s)/2)) with h1|h1
        · exact ih ok.1 hl hh hr h1
        · exact ih ok.2 hl hh h1 hs

#print axioms enclose
theorem part6 : check 2725 3000 = true := by decide +kernel
#print axioms part6
theorem part5 : check 2630 2725 = true := by decide +kernel
#print axioms part5
theorem part4 : check 2580 2630 = true := by decide +kernel
#print axioms part4
theorem part3 : check 2544 2580 = true := by decide +kernel
#print axioms part3
theorem part2 : check 2517 2544 = true := by decide +kernel
#print axioms part2
theorem part1 : check 2500 2517 = true := by decide +kernel
#print axioms part1
end Joint
