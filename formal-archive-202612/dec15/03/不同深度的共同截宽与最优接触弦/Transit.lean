namespace Transit
def weights (k : Nat) := [(12,250),(21,559),(26,743),(32,1218),(38,1678),(44,k)]
def profile := [(0,6,10,155),(6,10,36,155),(10,14,58,155),
  (14,17,77,125),(17,19,90,80),(19,20,100,40)]
def g (j : Nat) := 15000*j^2+200*j^3
def f (j : Nat) := 1000*j^3+15*j^4
def rad (i : Nat) :=
 let h := (1000000+727*i)^5
 let a := 1000^5+5*i^4*1000-10*i^2*1000^3
 let b := 5*i*1000^4+i^5-10*i^3*1000^2
 let d := 4000*h+3000*a*10^15-3*388*b*10^15
 decide (10*i^2*1000^3 < 1000^5+5*i^4*1000 ∧
   10*i^3*1000^2 < 5*i*1000^4+i^5 ∧
   d>0 ∧ d^3 ≥ 27000*9*1073^2*(1000^2+i^2)^5*10^30*h)
def test (j : Nat) := Id.run do
 let L := weights 2339
 let M := (L.map fun (i,k) => 240000*k*(j-i)).sum
 let base := (L.map fun (i,k) => 240000*k*(50-max j i)).sum
 let mut total := 0
 let mut spent := 0
 let mut load := 0
 for (l,r,b,i) in profile do
   let w := 2*b*(g r-g l)
   let v := b*(f r-f l)
   let R := w*j+20*v
   let u := min (M-spent) R
   spent:=spent+u
   let h := (1000000+727*i)^5
   let a := 1000^5+5*i^4*1000-10*i^2*1000^3
   let d := 5*i*1000^4+i^5-10*i^3*1000^2
   let den := d*10^15*R
   total:=total+((R-u)*(w*h-v*a*10^15)+den-1)/den
   load:=load+(u*w+R-1)/R
   if r==14 && spent<M then return (0,0)
 return (base/(50-j)-load,total)
theorem cones : profile.all (fun (_,_,_,h) => rad h) = true := by decide +kernel
#print axioms cones

def wide (N k : Nat) :=
 let D := 120000*N^2
 let prim := fun r =>
    let x := min (15*r) N
    150*x^2*N^2*15^2+1000*x^3*N*15+1875*x^4
 let lhs := (profile.map fun (l,r,b,_) => b*(prim r-prim l)).sum
 let rhs := ((weights k).map fun (j,w) => w*(N-5*j)).sum
 decide (100*N*lhs ≥ rhs*D*15^4)
theorem anchors :
 wide 250 2339 && wide 253 2500 && wide 258 2800 && wide 264 3210 && wide 275 4100 := by decide +kernel
theorem widths : [(12,2258),(21,1757),(26,1501),(32,1210),(38,950),(44,703)].all
 (fun (j,b) => let (g,h) := test j
               decide (g*b > 1000*h)) = true := by decide +kernel
#print axioms anchors
#print axioms widths
end Transit
