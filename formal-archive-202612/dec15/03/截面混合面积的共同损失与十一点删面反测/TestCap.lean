import Mathlib.Data.Rat.Defs
namespace TestCap
def U (x : ℚ) := min (20*(1+x)/21) (1-x)
def V (x : ℚ) := min (157*(1+x)/18) (5/2-x)
def u (x : ℚ) := max 0 (U x)
def v (x : ℚ) := V x + min 0 (U x)/2
def w (x : ℚ) := max 0 (2*U x + V x)
def top (h x : ℚ) := 10*(2-x)+1/2+h*(1+x)
def area (h x : ℚ) := (top h x+U x+V x)^2/2
def both (x : ℚ) := (u x)^2 + (v x)^2 + u x*v x
def first (x : ℚ) := 3*(u x)^2/4
def second (x : ℚ) := both x - (w x)^2/4
def cuts : List ℚ := [-1,-16/25,1/41,1,3/2,2]
def J (f : ℚ → ℚ) : ℚ :=
  ((cuts.zip cuts.tail).map fun (l,r) =>
    (r-l)*(l*f l+2*(l+r)*f ((l+r)/2)+r*f r)/6).sum
theorem signs :
    J first = 400/68921 ∧
    J (fun x => 3*(v x)^2/4) = 8731/500000 ∧
    J second = 585473/4000000 ∧
    J both = -(454946603/8615125000) ∧
    J (fun x => u x*v x) = -(108329453/1292268750) ∧
    J (area 2) < J both ∧ J both < J (area 3) := by decide +kernel

theorem breakpoints :
    (20*(1+(1:ℚ)/41)/21 = 1-1/41) ∧
    ((157:ℚ)*(1-16/25)/18 = 5/2+16/25) ∧
    (2*U (3/2)+V (3/2) = 0) ∧
    (cuts.all (fun x => decide (0 ≤ v x ∧ 0 ≤ V x ∧
        U x < top 2 x ∧ V x < top 2 x ∧ -U x < top 2 x ∧
        0 < top 2 x + U x + V x))) = true := by decide +kernel
#print axioms signs
#print axioms breakpoints
end TestCap
