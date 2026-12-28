import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Nat.Sqrt
namespace Span
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
def S : Nat := 1000000
def up (u v : Nat) := (u+v-1)/v
def a (p : Nat) := 10*p^2*S^3-S^5-5*p^4*S
def b (p : Nat) := 5*p*S^4+p^5-10*p^3*S^2
def g (u : Nat) := Nat.sqrt ((3*S-u)*(S+u)^3)/S
def I (k : Nat) := match k with
  | 40 => 904620 | 55 => 968810 | 70 => 1039690 | 85 => 1116730
  | 105 => 1228450 | 130 => 1381810 | 160 => 1585130 | _ => 1808990
def slope (k : Nat) :=
  let q:=k*1000
  (S^5+5*q^4*S-10*q^2*S^3)*S/b q
def intercept (k x y : Nat) :=
  let q:=k*1000
  let opp:=309017*S+951057*y+up (q*(951057*S-309016*y)) S
  up (max (I k*S^9) ((max (S^2+q*x) opp)^5)) (S^4*b q)
def plus (k l r x y p f t : Nat) : Nat :=
  let c:=t+slope k
  let d:=p+t*f/S
  let h:=intercept k x y
  let P:=fun z : Nat => (c*z+d*S-h*S)^3*(3*c*z+h*S-d*S)
  if r ≤ l then 0 else (P r - P l)/(c^2*S^4)
def minus (k l r y u v : Nat) : Nat :=
  let c:=slope k
  let d:=up ((S^2+k*1000*y)^5) (S^4*b (k*1000)) - v
  let P:=fun z : Nat => 6*u*d*z^2*S+4*d*S*z^3-4*u*c*z^3-3*c*z^4
  if r ≤ l then 0 else up (P r-P l) (S^3)
def ix (p f F x y : Nat) (far : Bool) :=
  let t:=up (F*S) p
  let st:=up F 3
  let piece:=fun (k l r:Nat) => plus k (max st (1000*l)) (1000*r) x y p f t
  let J:=if far then
     piece 190 0 440 + piece 160 440 595 + piece 130 595 745 +
     piece 105 745 819 + piece 85 819 898 + piece 70 898 918 + piece 55 918 946 +
     piece 40 946 1000
    else
     piece 160 0 530 + piece 130 530 791 + piece 105 791 879 +
     piece 85 879 915 + piece 70 915 941 + piece 55 941 1000
  let gmax:=g (max f (min F (2*S)))+1
  (Nat.sqrt J : Int) - up (t*gmax) S
def iy (u U v y : Nat) (far : Bool) :=
  let piece:=fun (k l r : Nat) => minus k (max (u/3) (1000*l)) (1000*r) y U v
  let J:=piece 105 0 865 + piece 85 865 917 + piece 70 917 945 +
     (if far then piece 55 945 966 + piece 40 966 1000 else piece 55 945 1000)
  up J (g U)
def aux (p : Nat) := S*a p+p*b p
def feeOne (p u : Nat) : Int :=
  ((u:Int)*a p*S^4-((S:Int)^2+(p:Int)^2)^5)/(b p*S^4)+1
def fee (l h U : Nat) : Int :=
  if U*S^5 ≤ aux l then feeOne l U else
  if aux h ≤ U*S^5 then feeOne h U else
  ((h:Int)*a h - b h*S)/S^5+1
def joint (l h _r _s : Nat) (f u U p P v V : Nat) : Int :=
 let n : Int := ((u:Int)+f)*((u:Int)^2+(f:Int)^2-6*S^2)-8*S^3
 let d : Int := n/((g f+g u+(if n≥0 then 2 else 0))*S:Nat)
 let dy : Nat := 2*(u-2*S)*(S+u)^2 / ((g u+1)*S)
 let Q := ((v:Int)-fee l h U).toNat
 d*(if d≥0 then p+v else P+V:Nat)+Q*((dy:Int)-d).toNat
def budget (l h r : Nat) :=
 let core := l ≥ 440000 && h ≤ 580000
 if r ≥ 705000 then (if core then 21000 else 70000)
 else if r ≥ 687000 then (if core then 34000 else 107000)
 else (if core then 61000 else 166000)
def box (l h r s : Nat) : Bool := Id.run do
 let f:=a l/S^4
 let F:=a h/S^4+1
 let u:=a r/S^4
 let U:=a s/S^4+1
 let p:=min (b l) (b h)/S^4
 let P:=if l ≤ 414214 then 1380000 else b l/S^4+1
 let v:=b s/S^4
 let V:=b r/S^4+1
 let d:=joint l h r s f u U p P v V
 let far:=r≥705000
 let loss:=iy u U v s far
 let val:=ix p f F h s far
 return decide (d+S*val > (S*(loss+budget l h r):Nat))
def table (k : Nat) : Bool :=
 let q:=k*1000
 let n:=S^5+5*q^4*S-10*q^2*S^3
 let V:=3*(S*n-224000*b q)
 let Z:=I k
 let L:=1097^2*(S^2+q^2)^5
 decide (224000*b q < n*S ∧
   700000*b q ≤ n*S ∧ n*S ≤ (if k=40 then 4940000 else 3550000)*b q ∧
   n*S + S*b q/3 ≤ (S^2+375000*q)^5/S^4 ∧
   (8*Z)^2*1000^2*S^8 ≥ 9*L ∧
   (4*Z*S^5+V)^3*1000^2 ≥ 27*Z*9*L*S^7 ∧
   (k > 105 ∨ Z*S^9 ≤ (S^2+660000*q)^5))
def array := [40,55,70,85,105,130,160,190].map table
theorem support : array.all id = true := by decide +kernel
#print axioms support
def cover (l h r s : Nat) : Nat → Bool
 | 0 => false
 | n+1 => box l h r s ||
    (if h-l≥s-r then cover l ((l+h)/2) r s n && cover ((l+h)/2) h r s n
     else cover l h r ((r+s)/2) n && cover l h ((r+s)/2) s n)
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
theorem lowL : cover 375000 440000 660000 687000 25 = true := by decide +kernel
#print axioms lowL
theorem lowC : cover 440000 580000 660000 687000 25 = true := by decide +kernel
#print axioms lowC
theorem lowR : cover 580000 635000 660000 687000 25 = true := by decide +kernel
#print axioms lowR
theorem midL : cover 375000 440000 687000 705000 25 = true := by decide +kernel
#print axioms midL
theorem midC : cover 440000 580000 687000 705000 25 = true := by decide +kernel
#print axioms midC
theorem midR : cover 580000 635000 687000 705000 25 = true := by decide +kernel
#print axioms midR
theorem highL : cover 375000 440000 705000 726543 25 = true := by decide +kernel
#print axioms highL
theorem highC : cover 440000 580000 705000 726543 25 = true := by decide +kernel
#print axioms highC
theorem highR : cover 580000 635000 705000 726543 25 = true := by decide +kernel
#print axioms highR
end Span
