namespace Mirror
abbrev Pt := Int × Int
def sub (a b : Pt) : Pt := (a.1-b.1,a.2-b.2)
def det (a b : Pt) := a.1*b.2-a.2*b.1
def edges (p : List Pt) := p.zip (p.rotateLeft 1)
def convex (p : List Pt) : Bool :=
 (edges p).all fun (i,j) => decide (i ≠ j) && p.all (fun k =>
    decide (k = i ∨ k = j ∨ 0 < det (sub j i) (sub k i)))
def mass (p : List Pt) := Id.run do
 let mut A := (0:Int)
 let mut v := ((0:Int),(0:Int))
 for a in p, b in p.rotateLeft 1 do
   let r := det a b
   A := A+r
   v := (v.1+(a.1+b.1)*r, v.2+(a.2+b.2)*r)
 return (A,v)
def base : List Pt := [(79,-100),(-80,100),(-100,40),(-99,-1)]
def B : List Pt := [(79,-100),(0,0),(-80,100),(-100,40),(-99,-1)]
def Q : List Pt := [(100,0),(-80,100),(-100,40),(-100,0),(-99,-1),(79,-100)]
theorem outline : convex base = true ∧ convex B = true ∧ convex Q = true ∧
    mass B = (20839,-2231520,102461) ∧ mass Q = (40879,-253480,104021) ∧
    -2231520*40879+253480*20839 < (-100:Int)*20839*40879 := by decide +kernel

def D : Int := 200*2231520*4*20839
def T (p : Pt) : Pt :=
 ((200*p.1+159*p.2)*2231520*4*20839,
   (p.2*2231520+102461*p.1)*2000*4*20839)
def G : Pt := ((159*102461-200*2231520)*2231520,0)
def dot (p q : Pt) := p.1*q.1+p.2*q.2
def exitTo (p q : Pt) := dot (sub (T p) G) (sub (T q) (T p))
theorem signs :
   D^2 < exitTo (100,0) (-80,100) ∧ D^2 < exitTo (-100,0) (79,-100) ∧
   base.all (fun q => decide (exitTo (0,0) q < 0)) = true ∧
   2*D < (T (-80,100)).2 ∧ (T (79,-100)).2 < -2*D := by decide +kernel
#print axioms outline
#print axioms signs
end Mirror
