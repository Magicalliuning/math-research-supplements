import Mathlib.Order.Defs.LinearOrder
namespace Routes
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096
def S : Nat := 100000
def a3 (x : Nat) : Int := 3*(x:Int)^2*S-S^3
def a4 (x : Nat) : Int := 6*(x:Int)^2*S^2-S^4-(x:Int)^4
def a5 (x : Nat) := 10*x^2*S^3-S^5-5*x^4*S
def b3 (x : Nat) := 3*x*S^2-x^3
def b4 (x : Nat) := 4*x*S^3-4*x^3*S
def b5 (x : Nat) := 5*x*S^4+x^5-10*x^3*S^2
def a6 (x : Nat) := a5 x * S + x*b5 x
def top (B x : Nat) : Int :=
  let b := (b5 x : Int)
  (S*((a5 x:Int)*B*S^5 - 100*((S:Int)^2+(x:Int)^2)^5)) / (b*B*S^5) + 1
def fee (B l h : Nat) : Int := Id.run do
 let c : Int := min 22400 (min (h/3+1) (15000*S/l+1))
 if 100*a6 l ≥ B*S^6 then return min c (top B l)
 if 100*a6 h ≤ B*S^6 then return min c (top B h)
 return min c (100*((a5 h:Int)*h-b5 h*S)/(B*S^5)+1)
def labels (k : Nat) := [(60,250),(105,559),(130,743),(160,1218),(190,1678),(220,k)]
def arm (A k x : Nat) :=
 let a := a5 x
 let b := b5 x
 let J := (S^2+x^2)
 ((labels k).map fun (i,w) =>
    let u := if i*S^5 ≥ 100*a then S*b*(A-i)/(A*S^5-100*a)
       else if i*S^4 ≥ 100*a4 x then
         (100*(J:Int)^4-i*a4 x*S^4).toNat/(100*b4 x*S^3)
       else (100*(J:Int)^3-i*a3 x*S^3).toNat/(100*b3 x*S^2)
    w*u).sum/10000
def shift (A k x : Nat) :=
 let a := a5 x
 ((labels k).map fun (i,w) =>
    w*(if i*S^5 ≥ 100*a then S*a*(A-i)/(A*S^5-100*a) else S*i/100)).sum/10000
structure Band where
  A : Nat
  B : Nat
  k : Nat
  t : Nat
  c : Nat
  u : Nat
def d1 : Band := ⟨250,253,2339,975,188,555⟩
def d2 : Band := ⟨253,258,2500,950,188,555⟩
def d3 : Band := ⟨258,264,2800,920,199,540⟩
def d4 : Band := ⟨264,275,3210,870,199,540⟩
def d5 : Band := ⟨275,300,4100,840,248,474⟩
def box (p : Band) (l h r s : Nat) : Bool := Id.run do
 if s < l || s < 45000 then return true
 let e := fee p.B l h
 let f := fee p.B r s
 if e+f<0 then return true
 let m := min 34500 (S*(e+f).toNat/(2*l)+1)
 let u := arm p.A p.k l + arm p.A p.k r - 800
 let g := shift p.A p.k s + 2 - shift p.A p.k l
 let j := shift p.A p.k r - (shift p.A p.k h + 2)
 let t : Int := p.t
 let z : Int := ((p.c*S+p.u*s+999)/1000:Nat)
 let cmp := fun (w : Nat) =>
   let Q : Int := S*e-(w:Int)*l
   let H : Int := max ((g:Int)*Q) ((j:Int)*Q)
   decide (((S-(w:Int))*u*S-H)*1000*t >
     ((t^2*S+(S-(w:Int))*10^6)*z)*S)
 return cmp 0 && cmp m
def cover (p : Band) (l h r s : Nat) : Nat → Bool
 | 0 => false
 | n+1 => box p l h r s ||
    (if h-l≥s-r then cover p l ((l+h)/2) r s n && cover p ((l+h)/2) h r s n
     else cover p l h r ((r+s)/2) n && cover p l h ((r+s)/2) s n)
def check (p : Band) := cover p 37500 71000 45000 71000 22
theorem enclose {α : Type} [LinearOrder α] (p : Band) (f : Nat → α)
    (x y : α) {l h r s : Nat} (k : Nat)
    (ok : cover p l h r s k = true) (hl : f l ≤ x) (hh : x ≤ f h)
    (hr : f r ≤ y) (hs : y ≤ f s) :
    ∃ L H R U, f L ≤ x ∧ x ≤ f H ∧ f R ≤ y ∧ y ≤ f U ∧ box p L H R U = true := by
  induction k generalizing l h r s with
  | zero => simp [cover] at ok
  | succ k ih =>
    by_cases h0 : box p l h r s = true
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
theorem ends :
  10000*b5 71000 ^ 2 ≤ 36*(S^2+71000^2)^5 ∧
  3*71000^2 < 16*S^2/10 ∧
  1000^2*(S^2+71000^2) < 1227^2*S^2 ∧
  810*1227 < 994000 ∧ 1227^4 < 23*10^11 ∧
  3*a5 45000*S^5 < (S^2+45000^2)^5 ∧
  100*1073^2 > 115*1000^2 ∧
  6*71000^2*S^2 > S^4+71000^4 := by decide +kernel
#print axioms enclose
#print axioms ends
theorem panel1 : check d1 = true := by decide +kernel
theorem panel2 : check d2 = true := by decide +kernel
theorem panel3 : check d3 = true := by decide +kernel
theorem panel4 : check d4 = true := by decide +kernel
theorem panel5 : check d5 = true := by decide +kernel
#print axioms panel1
#print axioms panel2
#print axioms panel3
#print axioms panel4
#print axioms panel5
end Routes
