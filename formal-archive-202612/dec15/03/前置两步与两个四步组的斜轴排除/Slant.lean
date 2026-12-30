import Mathlib.Data.Rat.Defs
namespace Slant
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def h3 (d w a b t : ℚ) : Bool :=
  let n := (d^2+w^2)*(a^2+b^2)
  decide (0 < t ∧ n < 64*t^2 ∧ 27*n*t < (4*t+a*d-b*w)^3)
def t3 (x : ℚ) := 4*x^3-3*x
def upper (a n l h : ℚ) : Nat → ℚ
  | 0 => h
  | i+1 =>
    let z := (l+h)/2
    let u := t3 (2*z-1)
    if u ≥ 0 ∨ u^2*n ≤ a^2 then upper a n l z i else upper a n z h i
def h6 (a b t : ℚ) : Bool :=
  let n := a^2+b^2
  let z := upper a n (3/4) 1 18
  let u := t3 (2*z-1)
  decide (0 < a ∧ 0 < t ∧ 3/4 ≤ z ∧ z ≤ 1 ∧ (0 ≤ u ∨ u^2*n ≤ a^2) ∧ z^6*n < t^2)

def cut (m k : ℚ) : Bool := h3 1 m 1 (-k) ((1+k*m)/3)
theorem start : cut (161/100) (8/10) && cut (256/100) (8/10) &&
    h6 1 (8/10) ((1+(8/10)*(161/100))/3) := by decide +kernel

def box (l r i j p q : ℚ) : Bool :=
  let a := l/1000
  let b := r/1000
  let k := i/1000
  let C := j/100000
  let U := p/100000
  let V := q/100000
  let d := 3*C/(1+k*a)
  let v : ℚ := 5/2
  let line := fun y t => h6 v y t && h3 d (a*d) v y t && h3 d (b*d) v y t
  let z := (1+k*a)/3
  let y := (z+1/3)/2
  let g := 2*(C^2+C*z+z^2)/(3*(C+z))
  h6 1 k C && cut a k && cut b k &&
  line (1-k*v) U && line (-1-k*v) V &&
  decide (0 < a ∧ a ≤ b ∧ 0 < k ∧ z ≤ C ∧ v*C < U ∧
    v*C+b*C/(1+k*b) < V ∧ k*(V-v/3) < 4/3 ∧
    (C^2-z^2)/2*(U+V-2*v*g)*(2+2*g+k*(U-V)) < a/3*y*(1+y-k*(V-v*y))^2)

theorem boxes :
    box 450 500 15 42559 140490 140930 &&
    box 500 550 40 43200 144900 143690 &&
    box 550 600 60 43735 149880 145940 &&
    box 600 650 90 44572 153040 149410 &&
    box 650 720 130 45756 157650 154160 &&
    box 720 800 170 47016 163120 159070 &&
    box 800 900 220 48699 169320 165410 &&
    box 900 1000 270 50500 173900 171970 &&
    box 1000 1100 300 51637 181060 176010 &&
    box 1100 1220 360 54033 185000 184290 &&
    box 1220 1340 430 57029 185230 194300 &&
    box 1340 1480 500 60230 187620 204610 &&
    box 1480 1610 540 62147 191390 210650 := by decide +kernel

def J (c : ℚ) :=
  let f := fun z : ℚ => c*z^2/2+(c-4)*z^3/3-z^4
  81/8*(f (27/64)-f (1/3))
def both (a b t : ℚ) : Bool :=
  h3 1 (416/1000) a b t && h3 (1266/1000) (204/1000) a b t
def t5 (u : ℚ) := 16*u^5-20*u^3+5*u
theorem tune :
    let m : ℚ := 45/100
    let d : ℚ := 1266/1000
    let u : ℚ := 9033/10000
    h3 1 0 1 0 (1/3) && h3 1 m 1 0 (1/3) &&
    h3 d 0 2 1 (1211/1000) && h3 d (d*m) 2 1 (1211/1000) &&
    decide (J (2422/1000) < 44/100 ∧ J (2410/1000) < 416/1000) &&
    h3 d 0 2 1 (1205/1000) && h3 d (d*44/100) 2 1 (1205/1000) &&
    both (6/10) (8/10) (601/1000) &&
    decide (t5 u < -(6/10) ∧ 601/1000 < u^5 ∧
      416/1000-8/10*(d-1) ≤ 204/1000 ∧ 3*27/64 < d ∧
      3*(34660/100000:ℚ) < 104/100 ∧ (998/1000:ℚ)^2 + (64/1000)^2 > 1) &&
    h3 1 (416/1000) (4/10) 1 (77975/100000) &&
    h3 (104/100) (384/1000) (4/10) 1 (77975/100000) &&
    both (998/1000) (64/1000) (28/100) &&
    !(h3 d (d*m) 2 1 (1205/1000)) &&
    !(h3 d (204/1000) (4/10) 1 (77975/100000)) := by decide +kernel

def co (g : ℚ) := 1-10*g^2+5*g^4
def si (g : ℚ) := 5*g-10*g^3+g^5
theorem angles :
    let x : ℚ := 18/100
    let y : ℚ := 125/1000
    let z : ℚ := 155/1000
    decide (3*(si x) > 0 ∧ co x > 6/10*(1+x^2)^2*(1017/1000) ∧
      1+x^2 < (1017/1000:ℚ)^2 ∧
      co y-3/10*si y > 0 ∧ (co y-3/10*si y)^2 > (6/10)^2*(1+(3/10)^2)*(1+y^2)^5 ∧
      co z < 13/10*si z ∧ co x < 13/10*si x ∧
      (8/10:ℚ)^2 > (6/10)^2*(1+(8/10)^2) ∧ (1:ℚ) > (6/10)^2*(1+(3/10)^2) ∧
      ((94/100:ℚ)*(998/1000)-6/100)^2 > (6/10)^2*(1+(94/100)^2)) := by decide +kernel
#print axioms start
#print axioms boxes
#print axioms tune
#print axioms angles
end Slant
