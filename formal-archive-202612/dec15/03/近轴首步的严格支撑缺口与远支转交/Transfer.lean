import Mathlib.Data.Nat.Sqrt
namespace Transfer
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


def V : List Nat := [10,13,17,21,25,30,36,44,54,68,90,125,180]
def cost (m : Nat) := max (cap 99819 S (m*1002+600) 10000) (cap 99819 S (m*1000-600) 10000)
def axial := up (1002*cap 99819 S 1 0) 1000
def H : List Nat := [91658,96568,104907,114460,127060,143802,164376,192301,227645,277583,356554,482785,681681]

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
  up (122000*u^3*sq (D*S^2)) ((max n 1)*S^4)
def cost3 (m : Nat) := max (cost m) (max (cap3 (m*1002+600) 10000) (cap3 (m*1000-600) 10000))
theorem supports : V.map cost3 = H ∧ axial = 36261 := by decide +kernel
def lines := H.zip V
def f (x Q : Nat) := 6*x^2*Q^2+8*x^3*Q+3*x^4
def g (x Q : Nat) := 4*x^3*Q+3*x^4
def wt (d e : Nat) := lines.foldl (fun w h => min w (h.1*d-(h.1+h.2*(S/10))*e)) (d*S)
def c4 (l : Nat) := up (3*S-l+4*sq ((S-l)*S/2)) 8
def test (t p b : Nat) : Bool := Id.run do
  if b < 33333 then return true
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
  let big := min r (h + up (60*sq (S^2-l^2)) 1000)
  let F := c4 l
  let low := max m ((33333-25)*1000*S/(1002*F))
  if low > big then return true
  let b := min 36261 (25 + up (1002*big*F) (1000*S))
  let t := up (1002*big*h) (1000*S)
  let p := S*low*(998*Nat.sqrt (S^2-h^2)-60*h)/(1000*(S^2-low*l))
  return test t p b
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
    99819^2 + (6000:Nat)^2 < S^2 ∧ 1002 * (99819:Nat) ≥ 1000*S ∧
    5*S^2 < (4*80902-S)^2 ∧ 1002 * c4 96000 < 1000*33308 ∧
    1002 * (6000:Nat) < 1000*33308 ∧
    5*(89442:Nat)^2 < 4*S^2 ∧ S^2 < 5*(44722:Nat)^2 ∧
    45*(cap 99819 S 1 0)^2 < 4*122000^2 ∧
    3*1002*(31000:Nat)<1000*S ∧ 3*(91658:Nat) < 100000+4*45000 ∧ cap3 600 10000 < S ∧ cap3 1 0 = 30125 ∧
    cap 99819 S 600 10000 < S ∧ cap 99819 S 1 0 = 36188 ∧
    lines.all (fun dv => decide (dv.2*36261 ≤ 10*dv.1)) = true := by decide +kernel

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
end Transfer

