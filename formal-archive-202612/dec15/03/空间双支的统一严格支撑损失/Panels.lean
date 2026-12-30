namespace Panels
set_option maxHeartbeats 800000
def marks (k : Nat) := [(12,250),(21,559),(26,743),(32,1218),(38,1678),(44,k)]
def panels := [(0,6,10,235,710),(6,10,36,200,613),(10,14,58,155,500),
   (14,17,77,125,433),(17,19,90,80,346),(19,20,100,40,283)]
def t (A r : Nat) := 150*r^2*A^2+1000*r^3*A+1875*r^4
def g (r : Nat) := 15000*r^2+200*r^3
def f (r : Nat) := 1000*r^3+15*r^4
def good (A k d : Nat) (ms : List Nat) : Bool :=
 let D := 120000*A^2
 let n := (panels.map fun (l,r,b,_,_) => (t A r-t A l)*b^2).sum
 let C := t A 20-A^4
 let mask := fun (v b : Nat) => min 10000000 (v*b)
 ms.length == 6 && decide (A ≥ 250 ∧ A < 300 ∧ C*100^2 ≤ n ∧ n*C*10^12 ≤ (d*100*D)^2) &&
 (((marks k).zip ms).all fun ((i,_),v) =>
  let N := ((marks k).map fun (j,w) => w*min i j*(A-5*max i j)).sum
  let s := (panels.map fun (l,r,b,_,_) => (t A r-t A l)*(mask v b)^2).sum
  let h := (panels.map fun (l,r,b,_,_) => (t A r-t A l)*b*mask v b).sum
  decide (s ≤ (t A 20-25*A^2*i^2)*10^14 ∧
   h*(10000*A*i) ≥ D*(d*1000*(10000*A*i)+10^9*N)))
theorem weights :
 good 250 2339 348324 [654853,217611,163392,131401,112002,97477] &&
 good 253 2500 337024 [654078,217249,163227,131037,111732,97264] &&
 good 258 2800 317572 [652822,216660,162956,130442,111288,96914] &&
 good 264 3210 292977 [651368,215975,162641,129821,110908,96503] &&
 good 275 4100 242772 [648842,214775,162087,129337,110365,95776] := by decide +kernel

def a (h : Nat) := 1000^5+5*h^4*1000-10*h^2*1000^3
def b (h : Nat) := 5*h*1000^4+h^5-10*h^3*1000^2
def cone (h i : Nat) :=
 let j := i*1000^4
 let D := 4000*j + 1000*a h - 224*b h
 let L := 1073^2*(1000^2+h^2)^5
 decide (1000^5+5*h^4*1000 > 10*h^2*1000^3 ∧
   10*h^3*1000^2 < 5*h*1000^4+h^5 ∧
   D > 0 ∧ D^3 ≥ 27000*L*j)
def cap (A y : Nat) :=
 (panels.map fun (l,r,u,h,i) =>
   let H := max ((1000000+y*h)^5) (A*i*10^25)
   let num := u*(2*(g r-g l)*H - (f r-f l)*a h*10^15)
   let den := 2*b h*10^15
   (num+den-1)/den).sum
def strip (A c m : Nat) :=
 [450,727].all fun y => decide (cap A y ≤ (1000*c+m*y)*1200)
theorem short : panels.all (fun (_,_,_,h,i) => cone h i) = true := by decide +kernel
theorem sides : strip 258 188 555 && strip 275 199 540 && strip 300 248 474 := by decide +kernel
#print axioms weights
#print axioms short
#print axioms sides
end Panels
