import Mathlib.Data.Nat.Sqrt
namespace Plain
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096
def S : Nat := 100000
def up (n d : Nat) := (n+d-1)/d
def sq (n : Nat) := Nat.sqrt n+1

def cmp6 (u m : Nat) : Bool :=
  let t : Int := 32*(u:Int)^6-48*(u:Int)^4*S^2+18*(u:Int)^2*S^4-S^6
  t ≥ 0 || t.natAbs^2*(m*m+100) ≤ m^2*S^12
def inv6 (m l u : Nat) : Nat → Nat
  | 0 => u
  | n+1 =>
    let x := (l+u)/2
    if cmp6 x m then inv6 m l x n else inv6 m x u n
def ca6 (m : Nat) :=
  up ((inv6 m 86603 S 15)^6 * sq ((m*m+100)*S^2)) (10*S^6)
def V : List Nat := [4,8,12,16,21,28,38,55,90,150,250]
def v5 : List Nat := [77975,83274,93487,106273,124155,150970,190940,260727,406681,658747,1080004]

theorem supports : V.map ca6 = v5 := by decide +kernel
def H := v5
def lines := H.zip V
def f (x Q : Nat) := 6*x^2*Q^2+8*x^3*Q+3*x^4
def g (x Q : Nat) := 4*x^3*Q+3*x^4
def wt (d e : Nat) := lines.foldl (fun w h => min w (h.1*d-(h.1+h.2*(S/10))*e)) (d*S)
def c4 (l : Nat) := up (3*S-l+4*sq ((S-l)*S/2)) 8
def test (t p b : Nat) : Bool := Id.run do
  if b < 33332 then return true
  if p < 45000 || t ≥ S then return false
  let b := max 33334 b
  let bins := 4
  let Q := 3*bins*S
  let mut save := 0
  let mut extra := 0
  for i in [0:bins] do
    let x := t*bins+i*(S-t)
    let X := x+(S-t)
    let d := f X Q - f x Q
    let e := g X Q - g x Q
    save := save+(p*d-wt d e)^2/d
    let y := S*bins+i*(3*b-S)
    let Y := y+(3*b-S)
    extra := extra+wt (f Y Q-f y Q) (g Y Q-g y Q)
  return decide (4*p*extra + Q^4*((S*S)/10000) < save)
def check (l h m r : Nat) : Bool := Id.run do
  let big := min r h
  let F := c4 l
  let low := max m (S^2/(3*F))
  if low > big then return true
  let t := up (big*h) S
  let p := S*low*(Nat.sqrt (S^2-h^2))/(S^2-low*l)
  return test t p 34660
def tree (l h m r : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    if check l h m r then true else
    let a := (l+h)/2
    let b := (m+r)/2
    if h-l > r-m then tree l a m r k && tree a h m r k
    else tree l h m b k && tree l h b r k

theorem boxes : tree 0 96000 0 S 18 = true := by decide +kernel

theorem endpoints :
    (3:Nat)*c4 96000 < S ∧ 5*S^2 < (223607:Nat)^2 ∧
    11*S+5*223607 < 64*34660 ∧ 3*S^2 < 4*86603^2 ∧
    3*(93487:Nat) < 120000+4*45000 ∧
    lines.all (fun dv => decide (dv.2*34660 ≤ 10*dv.1)) = true := by decide +kernel

theorem cover {α : Type} [LinearOrder α] (f : Nat → α) (x y : α)
    (n : Nat) {l h m r : Nat} (ok : tree l h m r n = true)
    (hl : f l ≤ x) (hh : x ≤ f h) (hm : f m ≤ y) (hr : y ≤ f r) :
    ∃ L H M R, f L ≤ x ∧ x ≤ f H ∧ f M ≤ y ∧ y ≤ f R ∧ check L H M R = true := by
  induction n generalizing l h m r with
  | zero => simp [tree] at ok
  | succ n ih =>
    by_cases h0 : check l h m r = true
    · exact ⟨l,h,m,r,hl,hh,hm,hr,h0⟩
    by_cases hf : h-l > r-m
    · simp [tree,h0,hf] at ok
      rcases le_total x (f ((l+h)/2)) with h1|h1
      · exact ih ok.1 hl h1 hm hr
      · exact ih ok.2 h1 hh hm hr
    · simp [tree,h0,hf] at ok
      rcases le_total y (f ((m+r)/2)) with h1|h1
      · exact ih ok.1 hl hh hm h1
      · exact ih ok.2 hl hh h1 hr

#print axioms supports
#print axioms boxes
#print axioms endpoints
#print axioms cover
end Plain
