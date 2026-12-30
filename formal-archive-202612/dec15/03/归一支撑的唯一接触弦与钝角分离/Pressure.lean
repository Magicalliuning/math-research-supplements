import Mathlib.Data.Nat.Sqrt
namespace Pressure
set_option maxHeartbeats 2200000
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


def a (y : Nat) := 10*y^2*S^2-S^4-5*y^4
def b (y : Nat) := 5*y*S^4+y^5-10*y^3*S^2
def norm (y : Nat) := (S^2+y^2)^5
def row (l h s r : Nat) : Bool := Id.run do
  let u := a l / S^3
  let v := b h / S^4
  let d := min (l/3) (15000*S/h)
  let m := up (a h) (S^3) - v*d/S
  if m == 0 then return true
  let A := max s (norm l / (S^8*m))
  if A > r then return true
  if A < 250000 then return false
  let t := u*S/r
  if t ≥ S then return false
  let D := v + u*d/S
  let p := S*D/(S-t)
  if p < 150000 then return false
  let p2 := S*(v+u/2)/(S-t)
  let w := (A+u)/6
  let z := (A+3*S)/6
  let q := up (6*S*(min (306000-2*w) (394000-3*w) - d*w/S)) (7*S+t)
  let q' := 394000-3*z
  let win := (27*S^3 + 27*t*S^2 + 9*t^2*S + t^3)*D*(p-q)^2
  let fee := (6*S^2*A^2 + 8*S^3*A + 3*S^4 - A^4)*q'*3*(p2+37500)
  return decide (win*A^4*p2 > fee*p^2*27*S^3)
def band (l h : Nat) := row l h 0 270000 && row l h 270000 280000 && row l h 280000 300000
def split (l h : Nat) : Nat → Bool
  | 0 => false
  | k+1 => band l h || (split l ((l+h)/2) k && split ((l+h)/2) h k)

theorem boxes : split 45000 72655 16 = true := by decide +kernel
theorem cover {α : Type} [LinearOrder α] (f : Nat → α) (x : α)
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

theorem endpoints :
  cap S S 20 10 = 105173 ∧ cap S S 30 10 = 136355 ∧
  108159*10 < 32*34650 ∧ 100000*10 < 32*34650 ∧
  105173*100 < 306*34650 ∧ 136355*100 < 394*34650 ∧
  4*741^3+600*1000^2 > 3*741*1000^2 ∧
  15*741^3 < 612*1000^3/100 ∧ 225*10000 < 394^2*16 ∧
  3*a 45000*S^6 < norm 45000 ∧
  (3000*a 37500*S+729*b 37500)*S^5 < 1000*norm 37500 ∧
  6*45000^2*S^2 > S^4+45000^4 ∧
  10*72655^3*S^2 > 5*72655*S^4+72655^5 ∧
  3*31^2*100+31*224*100 < 100^3 ∧
  100*(727^2+450^2)<224*727*450 := by decide +kernel
#print axioms boxes
#print axioms cover
#print axioms endpoints
end Pressure
