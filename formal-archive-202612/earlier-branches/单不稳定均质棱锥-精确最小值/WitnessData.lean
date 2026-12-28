import Std

/- Exact integer certificates in a common length unit. Base points are ordered
   clockwise, the apex label equals the length of the base list. -/
namespace Pyramid

abbrev Point := Int × Int × Int

structure Data where
  base : List (Int × Int)
  top : Point
  scale : Int

def n (p : Data) : Nat := p.base.length
def v (p : Data) (i : Nat) : Point :=
  if i = n p then p.top else
    let b := p.base[i]?.getD (0,0)
    (p.scale * b.1, p.scale * b.2, 0)

def x (q : Point) := q.1
def y (q : Point) := q.2.1
def z (q : Point) := q.2.2
def rim (p : Data) := List.range (n p)
def ids (p : Data) := List.range (n p + 1)
def succ (p : Data) (i : Nat) := (i+1) % n p
def across (a b c : Point) : Int :=
  (y b - y a)*(x c - x a) - (x b - x a)*(y c - y a)
def w (p : Data) (i : Nat) : Int :=
  across (0,0,0) (v p i) (v p (succ p i))

def isBase (p : Data) : Bool :=
  decide (n p ≥ 3) && decide (p.scale > 0) && decide (z p.top > 0) &&
  (rim p).all fun i =>
    decide (w p i > 0) && (rim p).all fun j =>
      (j == i || j == succ p i ||
       decide (across (v p i) (v p (succ p i)) (v p j) > 0))

def mass (p : Data) := ((rim p).map (w p)).sum
def fourMoment (p : Data) (c : Point → Int) : Int :=
  ((rim p).map fun i =>
    w p i * (c (v p i) + c (v p (succ p i)) + c p.top)).sum

def clears (p : Data) (g : Point) (d : Int) : Bool :=
  decide (0 < d) && decide (0 < mass p) && [x,y,z].all fun c =>
    decide (4 * mass p * c g = d * fourMoment p c)

def prod (a b g : Point) (d : Int) : Int :=
  (d*x a-x g)*(x b-x a) + (d*y a-y g)*(y b-y a) + (d*z a-z g)*(z b-z a)

def edge (p : Data) (i j : Nat) : Bool :=
  i != j && (i == n p || j == n p || succ p i == j || succ p j == i)

def strict (p : Data) (g : Point) (d : Int) (root : Nat) : Bool :=
  decide (root < n p + 1) && (ids p).all fun i =>
    if i == root then (ids p).all fun j =>
      i == j || decide (prod (v p i) (v p j) g d < 0)
    else (ids p).any fun j =>
      edge p i j && decide (0 < prod (v p i) (v p j) g d)

def mirror (p : Data) : Bool :=
  y p.top == 0 && (rim p).all fun i =>
    let j := (n p-i) % n p
    x (v p i) == x (v p j) && y (v p i) == -y (v p j)

-- Closed-base witness from note #2436816.
def reflected : Data :=
  ⟨[(-100000,0), (-67307,46892), (-43373,63277), (-19470,69918), (3488,68738), (24163,60460), (40785,45565), (50892,24778), (50892,-24778), (40785,-45565), (24163,-60460), (3488,-68738), (-19470,-69918), (-43373,-63277), (-67307,-46892)],
   (198054848822048,0,3920330609000),3920330609⟩
-- Taylor Bereiter, public repository at 2efa6e9bc525d61a9e5d3f6e9d720019c96755ce.
def prior : Data :=
  ⟨[(2632,-1106), (-197,-2683), (-1099,-2617), (-1923,-2271), (-2608,-1691), (-3106,-924), (-3377,-13), (-3381,1003), (-3060,2085), (-2295,3208), (-7,4846), (2325,3093), (3090,1710), (3210,267)],
   (458,-2566,20),1⟩

def c16 : Point := (0,0,980082652250)
def cB : Point := (12640371,-15430118,467811800)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem base16 : isBase reflected = true := by decide +kernel
theorem mass16 : clears reflected c16 1 = true := by decide +kernel
theorem signs16 : strict reflected c16 1 0 = true := by decide +kernel

theorem baseB : isBase prior = true := by decide +kernel
theorem massB : clears prior cB 93562360 = true := by decide +kernel
theorem signsB : strict prior cB 93562360 10 = true := by decide +kernel

theorem mirror16 : mirror reflected = true := by decide +kernel

end Pyramid
