import Mathlib.Data.Nat.Sqrt
namespace TwinAxis
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
def S : Nat := 100000
def up (n d : Nat) := (n+d-1)/d
def sq (n : Nat) := Nat.sqrt n+1
def cmp (u D : Nat) (q : Int) : Bool :=
  let t : Int := 16*(u:Int)^5-20*(u:Int)^3*S^2+5*(u:Int)*S^4
  if q < 0 then t ≥ 0 || t.natAbs^2*D ≤ q.natAbs^2*S^8
  else t ≥ 0 && q.natAbs^2*S^8 ≤ t.natAbs^2*D
def invert (D : Nat) (q : Int) (l u : Nat) : Nat → Nat
  | 0 => u
  | n+1 =>
    let m := (l+u)/2
    if cmp m D q then invert D q l m n else invert D q m u n
def cap (l h m n : Nat) :=
  let D := m*m+n*n
  let q : Int := (n:Int)*(sq (S^2-l^2))-(m:Int)*l
  let u := invert D q 80902 S 15
  up (h*u^5*sq (D*S^2)) ((max n 1)*S^6)


def V : List Nat := [8,10,13,17,21,25,30,36,44,54,68,90,125,180,250]
def cost (m : Nat) := cap S S m 10
def cmp3 (u D : Nat) (q : Int) : Bool :=
  let t : Int := 4*(u:Int)^3-3*(u:Int)*S^2
  if q < 0 then t ≥ 0 || t.natAbs^2*D ≤ q.natAbs^2*S^4
  else t ≥ 0 && q.natAbs^2*S^4 ≤ t.natAbs^2*D
def invert3 (D : Nat) (q : Int) (l u : Nat) : Nat → Nat
  | 0 => u
  | n+1 =>
    let m := (l+u)/2
    if cmp3 m D q then invert3 D q l m n else invert3 D q m u n
def cap3 (m n : Nat) :=
  let D := m*m+n*n
  let q : Int := (n:Int)*44722-(m:Int)*89442
  let u := invert3 D q 50000 S 16
  up (116300*u^3*sq (D*S^2)) ((max n 1)*S^4)

def H : List Nat := [75974,79420,86035,96532,108159,120438,136355,155951,182587,216325,264019,339483,460107,650222,892502]
def lines := H.zip V
def f (x Q : Nat) := 6*x^2*Q^2+8*x^3*Q+3*x^4
def g (x Q : Nat) := 4*x^3*Q+3*x^4
def wt (d e : Nat) := lines.foldl (fun w h => min w (h.1*d-(h.1+h.2*(S/10))*e)) (d*S)

def num := 3*S
def tail (w : Nat) :=
  let z := min 34350 w
  let d := f (3*w) num - f S num
  let e := g (3*w) num - g S num
  let t := f (3*z) num - f S num
  let u := g (3*z) num - g S num
  2*(wt d e + (1374000*t-5374000*u))
def test (t p w : Nat) : Nat := Id.run do
  if p < 45000 || t ≥ S then return 0
  let bins := 6
  let Q := 3*bins*S
  let mut save := 0
  for i in [0:bins] do
    let x := t*bins+i*(S-t)
    let X := x+(S-t)
    let d := f X Q - f x Q
    let e := g X Q - g x Q
    save := save+(p*d-wt d e)^2/d
  return (save - p*tail w*bins^4)/(Q^4*p)
def a (y : Nat) := 10*y^2*S^2-S^4-5*y^4
def b (y : Nat) := 5*y*S^4+y^5-10*y^3*S^2
def check (m n l h : Nat) : Bool := Id.run do
  let t := up (n * a h) (S^4)
  let p := m*b h/(S^5-m*a l)
  return decide (test t p n > 1)
def tree (m n l h : Nat) : Nat → Bool
  | 0 => false
  | k+1 => check m n l h || (tree m n l ((l+h)/2) k && tree m n ((l+h)/2) h k)
theorem boxes :
   tree 33333 34000 43500 69400 16 = true ∧
   tree 34000 34400 43900 69400 16 = true ∧
   tree 34400 34660 44200 69400 16 = true := by decide +kernel

theorem cover {α : Type} [LinearOrder α] (f : Nat → α) (x : α)
    (k : Nat) {m n l h : Nat} (ok : tree m n l h k = true)
    (hl : f l ≤ x) (hh : x ≤ f h) :
    ∃ L H, f L ≤ x ∧ x ≤ f H ∧ check m n L H = true := by
  induction k generalizing l h with
  | zero => simp [tree] at ok
  | succ k ih =>
    by_cases h0 : check m n l h = true
    · exact ⟨l,h,hl,hh,h0⟩
    · simp [tree,h0] at ok
      rcases le_total x (f ((l+h)/2)) with h1|h1
      · exact ih ok.1 hl h1
      · exact ih ok.2 h1 hh

def norm (y : Nat) := (S^2+y^2)^5
def first (y r : Nat) : Bool :=
  decide (10*a y*S < 7*b y ∧
    (a y*S^2 + 5400*b y)*S^5 < r * norm y)
theorem angles :
   first 43500 33333 = true ∧ first 43900 34000 = true ∧ first 44200 34400 = true ∧
   (a 69400*S^2)^2 > 99280^2 * norm 69400 ∧
   6*43500^2*S^2 > S^4+43500^4 ∧
   40*b 500 > (S^4+5*500^4-10*500^2*S^2)*S ∧
   34660*((S^2-500*43500)^5 + 40*b 500*S^5) <
     1374000*b 500*S^5 + 34660*(S^4+5*500^4-10*500^2*S^2)*S^6
   := by decide +kernel

theorem supports :
   V.map cost = H ∧ lines.all (fun dv => decide (dv.2*34660 ≤ 10*dv.1)) = true ∧
   cap3 1 0 = 28717 ∧ cap3 25 4 = 219077 ∧ cap S S 25 4 = 245234 ∧
   5*(89442:Nat)^2 < 4*S^2 ∧ S^2 < 5*(44722:Nat)^2 ∧
   5*104000^2 < 4*(116300:Nat)^2 ∧
   (64*34660-11*S)^2 > 125*S^2 ∧ (64*34650-11*S)^2 < 125*S^2 ∧
   5*S^2 < (4*80902-S)^2 := by decide +kernel

def band (l h : Nat) : Bool :=
   decide (a l ≥ 2*S^4 ∧ 10*b h + 5*S*a l ≥ 14*S^5 ∧
           10*norm l + 14*b h*S^5 > 28*a h*S^6)
def split (l h : Nat) : Nat → Bool
 | 0 => false
 | k+1 => band l h || (split l ((l+h)/2) k && split ((l+h)/2) h k)
theorem edge :
   split 61000 72655 12 = true ∧
   2*norm 61000 + 3*b 61000*S^5 > 6*a 61000*S^6 ∧
   10*72655^3*S^2 > 5*72655*S^4+72655^5 ∧
   6*61000^2*S^2 > S^4+61000^4 := by decide +kernel
theorem edgeCover {α : Type} [LinearOrder α] (f : Nat → α) (x : α)
    (k : Nat) {l h : Nat} (ok : split l h k = true)
    (hl : f l ≤ x) (hh : x ≤ f h) :
    ∃ L H, f L ≤ x ∧ x ≤ f H ∧ band L H = true := by
  induction k generalizing l h with
  | zero => simp [split] at ok
  | succ k ih =>
    by_cases h0 : band l h = true
    · exact ⟨l,h,hl,hh,h0⟩
    · simp [split,h0] at ok
      rcases le_total x (f ((l+h)/2)) with h1|h1
      · exact ih ok.1 hl h1
      · exact ih ok.2 h1 hh
#print axioms supports
#print axioms angles
#print axioms boxes
#print axioms cover
#print axioms edge
#print axioms edgeCover
end TwinAxis
