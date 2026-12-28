import Mathlib.Data.Nat.Sqrt
namespace Orbit
set_option maxHeartbeats 1800000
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
def lines (l h b : Nat) :=
  [4,8,12,16,21,28,38,55,90].map (fun m =>
    (max (max (cap l h m 10) (up (m*b) 10)) (if m=4 then 43000 else if m=8 then 31000 else 28000),m*(S/10)))
def W (x Q : Nat) := 6*x^2*Q^2+8*x^3*Q+3*x^4
def cost (x X p Q : Nat) (whole : Bool) (dv : Nat × Nat) :=
  let (d,v) := dv
  let D := W X Q - W x Q
  let E := 4*(X^3-x^3)*Q+3*(X^4-x^4)
  let r := d*D-(d+v)*E
  let G := p*D-r
  let H := if whole then p*D+r else p*D
  D*G^2/H^2
def passes (whole : Bool) (b t p : Nat) (cs : List (Nat × Nat)) : Bool := Id.run do
  if 3*b < S then return true
  if b > 42188 || p = 0 || t ≥ S then return false
  let bins := 6
  let Q := 3*bins*S
  let mut saved := 0
  for i in [0:bins] do
    let x := bins*t+i*(3*b-t)
    let X := x+3*b-t
    saved := saved+(cs.map (cost x X p Q whole)).foldl max 0
  return decide (W (3*bins*b) Q < Q^4 + saved)
def hit (l h : Nat) :=
  let b := min 42188 (cap l h 1 0)
  let p := l*S/(sq (S^2-l^2))
  let t := up (h*h) S
  passes false b t p (lines l h b)
def small (a A l h : Nat) :=
  let u := min (up (S+h) 2) (h+up (64*sq (S^2-l^2)) 1000)
  let f := up (3*S-l+4*sq ((S-l)*S/2)) 8
  let u := min A u
  let b := min 42188 (min (cap 99800 S 1 0) (up (u*f) S))
  let r := max a (S^2/(3*f))
  let p := S*r*(Nat.sqrt (S^2-h^2))/(S^2-r*l)
  let t := up (h*u) S
  a > u || passes true b t p (lines 99800 S b)

def run (g : Nat → Nat → Bool) (l h : Nat) : Nat → Nat × Bool
  | 0 => (0,false)
  | n+1 => if g l h then (1,true) else
      let m := (l+h)/2
      let a := run g l m n
      let b := run g m h n
      (a.1+b.1,a.2 && b.2)

def bands : List (Nat × Nat) := [(40000,60000),(60000,65000),(65000,70000),
  (70000,73000),(73000,75000),(75000,77000),(77000,80000),(80000,90000),(90000,100000)]
theorem mainBoxes : (run hit 33000 99800 12).2 = true := by decide +kernel
theorem nearBoxes : bands.all (fun z => (run (small z.1 z.2) 0 96000 12).2) = true := by
  decide +kernel
theorem thresholds :
    5*S^2 < (4*80902-S)^2 ∧ S^2-99800^2 < 6400^2 ∧
    3*(3*S-96000+4*sq ((S-96000)*S/2)) < 8*S ∧
    4*(3*S+4*sq (S*S/2)) < 6*4*S ∧
    (81:Nat)^2*(100+4^2)*S^2 ≤ (2*64*10*43000+81*4*S)^2 ∧
    (81:Nat)^2*(100+8^2)*S^2 ≤ (2*64*10*31000+81*8*S)^2 ∧
    (81:Nat)^2*(100+12^2)*S^2 ≤ (2*64*10*28000+81*12*S)^2 := by
  decide +kernel
theorem cover {α : Type} [LinearOrder α] (f : Nat → α) (x : α)
    (g : Nat → Nat → Bool) (n : Nat) {l h : Nat}
    (hok : (run g l h n).2 = true) (hl : f l ≤ x) (hu : x ≤ f h) :
    ∃ a b, f a ≤ x ∧ x ≤ f b ∧ g a b = true := by
  induction n generalizing l h with
  | zero => simp [run] at hok
  | succ n ih =>
    by_cases h0 : g l h = true
    · exact ⟨l,h,hl,hu,h0⟩
    simp [run,h0] at hok
    rcases le_total x (f ((l+h)/2)) with h1|h1
    · exact ih hok.1 hl h1
    · exact ih hok.2 h1 hu
#print axioms mainBoxes
#print axioms nearBoxes
#print axioms thresholds
#print axioms cover
#eval run hit 33000 99800 12
#eval bands.map fun (a,A) => run (small a A) 0 96000 12
end Orbit
