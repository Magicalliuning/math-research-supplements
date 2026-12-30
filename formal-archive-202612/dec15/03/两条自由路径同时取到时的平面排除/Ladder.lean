import Mathlib.Data.Int.Basic
namespace Ladder
set_option maxHeartbeats 2400000
def S : Int := 10000
def a (x : Int) := 10*x^2*S^2-S^4-5*x^4
def b (x : Int) := 5*x*S^4+x^5-10*x^3*S^2
def N (x : Int) := (S^2+x^2)^5
def hi (l h : Int) :=
  15*h*S^12 - 63*l^5*S^8 - 85*l^7*S^6 - 31*l^9*S^4 + 9*h^11*S^2 + 6*h^13
def band (l h : Int) : Bool := Id.run do
  let E := 2*hi l h + 7*S^13
  let u := a l
  let v := a h
  let lo := 5*l*S^4+l^5-10*h^3*S^2
  let high := 5*h*S^4+h^5-10*l^3*S^2
  let z := 125*lo-28*v*S
  let j := if z ≥ 0 then u else v
  if 250*E ≥ 2016*S^13 + 5*(3*S^4+2*j)*z*S^4 then return false
  if 125*E ≥ 1008*S^13 + 6*(2*S^4+j)*z*S^4 then return false
  if 5*(3*S^4+2*u)*u ≥ 72*S^8 then return true
  let g := 219*S^8+20*u*S^4-20*v^2
  let y := if E ≥ 0 then high else lo
  return decide (0 < lo ∧ g > 0 ∧ 10*E*y + 360*v*S^14 < N l*g)
def split (l h : Int) : Nat → Bool
  | 0 => false
  | k+1 => band l h || (split l ((l+h)/2) k && split ((l+h)/2) h k)

theorem boxes : split 3750 7270 15 = true := by decide +kernel
theorem cover {α : Type} [LinearOrder α] (f : Int → α) (x : α)
    (k : Nat) {l h : Int} (ok : split l h k = true)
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
theorem endpoints : 5*1000^2 < (100:Nat)*224^2 ∧
    727*9*(1000^2+224^2) < (7:Nat)*1000^3 ∧
    6*6100^2*S^2 > S^4+6100^4 ∧ a 6100 > 2*S^4 ∧ 1000*b 6100 > 224*a 6100*S ∧
    a 3750 > 0 ∧ (4:Nat)*727^2 < 3*1000^2 := by decide +kernel
#print axioms boxes
#print axioms cover
#print axioms endpoints
end Ladder
