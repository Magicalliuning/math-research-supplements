import Mathlib.Order.Defs.LinearOrder
namespace Sector
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
def S : Nat := 1000000
def a5 (x : Nat) := 10*x^2*S^3-S^5-5*x^4*S
def b5 (x : Nat) := 5*x*S^4+x^5-10*x^3*S^2
def neg (q : Nat) := S^5+5*q^4*S-10*q^2*S^3
def lng (q y : Nat) := (S^2+q*y)^5
def safe (q D r T : Nat) :=
  let L := 1097^2*(S^2+q^2)^5
  let U := r^2*L
  let V := r*(neg q*S-D*b5 q)*S^3
  decide (U*S^8 ≤ (8*T)^2*1000^2 ∧
    (4*T+V)^3*1000^2 ≥ 27*U*T*S^8)
def hs : List Nat := [10,20,30,40,50,65,80,100,125,155,195]
def slim : List Nat := [40,55,70,85,105,125]
def smallRow (k : Nat) :=
  let q := k*1000
  safe q 224000 3000000 (lng q 660000) &&
  decide (lng q 660000 ≥ S^5*(neg q+b5 q/4+1) ∧ 0 < neg q ∧ 0 < b5 q)
def longRow (k : Nat) :=
  let q := k*1000
  let opp := (309016*S+951056*680000+q*(951056*S-309017*680000)/S)^5
  let F := max (lng q 450000) opp
  safe q 224000 2556000 (lng q 660000) &&
  safe q 224000 3000000 (lng q 680000) &&
  safe q 0 2556000 (lng q 450000) &&
  safe q 0 3000000 F &&
  decide (q ≤ 195000 ∧ 224000*b5 q < neg q*S)
def limits : Bool :=
  decide (a5 680000 < 2556000*S^4 ∧
    951056^2+309017^2 < S^2 ∧
    a5 635000 > 2200000*S^4 ∧ b5 710000 > 0 ∧
    10000^2*(a5 635000)^2 < 9928^2*(S^2+635000^2)^5)
def mean (a u : Nat) := 2*(a*a+a*u+u*u)/(9*(a+u))
def top (y z : Nat) :=
  let upper := fun (k:Nat) =>
    let q := k*1000
    (lng q y-neg q*z*S^4) / (b5 q*S^4)+1
  slim.foldl (fun p q=>min p (upper q)) (upper 85)
def box (l h r s : Nat) : Bool := Id.run do
 if h < l || s < r || s < l then return true
 let a := a5 l/S^4
 let u := a5 r/S^4
 let b := b5 h/S^4
 let v := b5 s/S^4
 let A := a5 h/S^4+1
 let U := a5 s/S^4+1
 let B := b5 l/S^4+1
 let V := b5 r/S^4+1
 if 10000^2*(a*u-B*V)^2 ≥ 9928^2*(A^2+B^2)*(U^2+V^2) then return true
 let z := mean a u
 let w := mean u (3*S)
 let W := mean U (3*S)+1
 let low := (u+z)*b+(a+z)*v-(U-a)*top s z
 let high := (U+W)*B+(A+W)*V
 return decide ((a+u)*low^2 > 4*(9*S^2-u^2)*top s w*high)
def cover (l h r s : Nat) : Nat → Bool
 | 0 => false
 | n+1 => box l h r s ||
    (if h-l≥s-r then cover l ((l+h)/2) r s n && cover ((l+h)/2) h r s n
     else cover l h r ((r+s)/2) n && cover l h ((r+s)/2) s n)
def check := cover 635000 710000 660000 726543 20
theorem enclose {α : Type} [LinearOrder α] (f : Nat → α)
    (x y : α) {l h r s : Nat} (k : Nat)
    (ok : cover l h r s k = true) (hl : f l ≤ x) (hh : x ≤ f h)
    (hr : f r ≤ y) (hs : y ≤ f s) :
    ∃ L H R U, f L ≤ x ∧ x ≤ f H ∧ f R ≤ y ∧ y ≤ f U ∧ box L H R U = true := by
  induction k generalizing l h r s with
  | zero => simp [cover] at ok
  | succ k ih =>
    by_cases h0 : box l h r s = true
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
theorem rows : (limits && slim.all smallRow && hs.all longRow) = true := by decide +kernel
#print axioms rows
theorem high : check = true := by decide +kernel
#print axioms high
end Sector
