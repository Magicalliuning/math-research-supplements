namespace Joint
def m (i : Nat) := 15000*i^2+400*i^3+3*i^4
def bands := [(0,6,10),(6,10,36),(10,14,58),(14,17,77),(17,19,90),(19,20,100)]
def neg := [(12,250),(21,559),(26,743),(32,1218),(38,1678),(44,2339)]
def masks := [(12,654853),(21,217611),(26,163392),(32,131401),(38,112002),(44,97477)]
def n := (bands.map fun (l,r,b) => (m r-m l)*b^2).sum
def mask (v b : Nat) := min 10000000 (v*b)
def need (i : Nat) :=
 (neg.map fun (j,k) => k*min i j*(50-max i j)).sum
def test (i v : Nat) :=
 let s := (bands.map fun (l,r,b) => (m r-m l)*(mask v b)^2).sum
 let h := (bands.map fun (l,r,b) => (m r-m l)*b*mask v b).sum
 decide (s ≤ (m 20-2500*i^2)*10^14 ∧
   h*(500000*i) ≥ 12000000*(348324*1000*(500000*i)+10^9*need i))
theorem scale : m 20 = 9680000 ∧ 3430000*100^2 ≤ n ∧
   n*3430000*10^12 ≤ (348324*100*12000000)^2 := by decide +kernel
theorem rows : masks.all (fun (i,v) => test i v) = true := by decide +kernel
#print axioms scale
#print axioms rows
def g (i : Nat) := 15000*i^2+200*i^3
def total := (bands.map fun (l,r,b) =>
 let p := g r-g l
 let q := 5*((m r-m l)-p)
 b*min (306*p-100*q) (394*p-150*q)).sum
def bars := [90,147,132,115,97,55]
def target := ((neg.zip bars).map fun ((_,k),v) => k*v).sum
theorem exampleGap : 120000 * target > total ∧ target = 634230 ∧ total = 75496030300 := by decide +kernel
#print axioms exampleGap
end Joint
