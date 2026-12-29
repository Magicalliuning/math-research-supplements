import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer Bell contractions and phase dependence for a single singlet block.
All two-bit pairs are read in the indicated order. -/
namespace Clone2.Singlet

abbrev Bit := Fin 2
abbrev Tensor := Bit → Bit → Bit → Bit → Bit → Bit → ℤ

def eps (a b : Bit) : ℤ := if a = b then 0 else if a = 0 then 1 else -1
def bar (a : Bit) : Bit := 1-a

/-- Three unnormalized singlets, in R1,R2,A1,A2,B1,B2 order. -/
def input : Tensor := fun i j a b c d => eps i a * eps j d * eps c b

def term (n : Fin 3) : Tensor := fun i j a b c d =>
  let r := input i j a b c d
  let u := input i j b a c d
  let v := input i j a b d c
  let w := input i j b a d c
  if n = 0 then r-u-v+w else if n = 1 then 2*(r-w) else r+u+v+w

def sum2 (f : Bit → ℤ) := f 0 + f 1

def read (k : Fin 4) (v : Tensor) (r t : Bit) :=
  sum2 fun i => sum2 fun j => eps i (bar i) * eps j (bar j) *
    if k = 0 then v i j (bar i) (bar j) r t
    else if k = 1 then v i j (bar i) t r (bar j)
    else if k = 2 then v i j r (bar j) (bar i) t
    else v i j r t (bar i) (bar j)

def table (k : Fin 4) (n : Fin 3) : ℤ :=
  if k = 1 then (if n = 0 then 1 else if n = 1 then 6 else 9)
  else if k = 2 then (if n = 0 then 1 else if n = 1 then 6 else -3)
  else (if n = 0 then 2 else if n = 1 then 6 else 0)

theorem contraction : ∀ k n r t, read k (term n) r t = table k n * eps r t := by
  decide +kernel

theorem normalized : (sum2 fun i => sum2 fun j => sum2 fun a => sum2 fun b =>
    sum2 fun c => sum2 fun d => (input i j a b c d)^2) = 8 := by
  decide +kernel

theorem endpoints : ∀ k : Fin 4, k = 0 ∨ k = 3 →
    ∀ r t, read k input r t = 2 * eps r t := by
  decide +kernel

/-- Squared absolute value of 1+6z+az^2, with z=x+iy. -/
noncomputable def mag (a x y : ℝ) :=
  (1+6*x+a*(x^2-y^2))^2 + (6*y+2*a*x*y)^2

theorem ray (x y : ℝ) (hz : x^2+y^2 = 1) :
    mag 9 x (-y) = (10+6*x)^2 ∧ mag (-3) x y = 52-24*x-12*x^2 := by
  have h : y^2 = 1-x^2 := by linarith
  have form (a z : ℝ) : mag a x z =
      (1+6*x+a*(x^2-z^2))^2 + (6+2*a*x)^2*z^2 := by unfold mag;ring
  rw [form,form,neg_sq,h]
  constructor <;> ring

theorem actual (x y : ℝ) (hz : x^2+y^2 = 1) :
    (1/4 + mag 9 x (-y)/256 + mag (-3) x y/256 + 1/4)/4 = (35+12*x+3*x^2)/128 := by
  rw [(ray x y hz).1,(ray x y hz).2]
  ring

end Clone2.Singlet
