import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Two competing half-spaces, for the uniform-solid vertex problem.
   Local identities and a universal two-disk implication. The geometry,
   angular monotonicity, and tetrahedral integration are written separately. -/
namespace CapBudget
set_option maxHeartbeats 500000
def T (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,x)
  | n+1 => let p := T x n; (p.2,2*x*p.2-p.1)
def angleOK (n : ℕ) (x s : ℚ) : Bool :=
  decide (1 - 2/(n:ℚ)^2 ≤ x ∧ x < 1 ∧ 0 < (T x n).1 ∧ x^n < s)
theorem cosineRows :
    angleOK 3 (8661/10000) (65/100) = true ∧
    angleOK 4 (9239/10000) (729/1000) = true ∧
    angleOK 7 (975/1000) (84/100) = true ∧
    angleOK 8 (9808/10000) (857/1000) = true ∧
    angleOK 9 (98482/100000) (872/1000) = true ∧
    angleOK 10 (98770/100000) (884/1000) = true ∧
    angleOK 12 (992/1000) (91/100) = true := by decide +kernel

-- Squared-price certificate for the sum of two linear functionals.
def Cert (t s u v c d q L : ℝ) : Prop :=
  let U := u + c/2 + q*t
  let V := v + d/2 + q*s
  let D := 2*(L-(c^2+d^2)/(16*q)) - t*U - s*V
  0 < q ∧ 0 < D ∧ (t^2+s^2)*(U^2+V^2) < D^2

theorem price {t s u v c d q L a f b g : ℝ}
    (hA : a^2+f^2 ≤ t*a+s*f) (hB : b^2+g^2 ≤ a*b+f*g)
    (hc : Cert t s u v c d q L) : u*a+v*f+c*b+d*g < L := by
  let U := u + c/2 + q*t
  let V := v + d/2 + q*s
  let D := 2*(L-(c^2+d^2)/(16*q)) - t*U - s*V
  change 0 < q ∧ 0 < D ∧ (t^2+s^2)*(U^2+V^2) < D^2 at hc
  obtain ⟨hq,hd,hlt⟩ := hc
  have h1 : c*(b-a/2)+d*(g-f/2) ≤ q*(a^2+f^2)+(c^2+d^2)/(16*q) := by
    rw [add_comm (q*(a^2+f^2)), ← sub_le_iff_le_add]
    apply (le_div_iff₀ (by positivity : 0 < 16*q)).2
    linarith only [sq_nonneg (4*q*(2*b-a)-c), sq_nonneg (4*q*(2*g-f)-d),
      mul_le_mul_of_nonneg_left hB (sq_nonneg q)]
  have h2 : (U*(2*a-t)+V*(2*f-s))^2 ≤ (t^2+s^2)*(U^2+V^2) := by
    linarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ U^2+V^2 by positivity),
      sq_nonneg (U*(2*f-s)-V*(2*a-t))]
  have h3 : U*(2*a-t)+V*(2*f-s) < D := by nlinarith
  have h4 : U*a+V*f+(c^2+d^2)/(16*q) < L := by
    unfold D at h3
    linarith only [h3]
  unfold U V at h4
  linarith only [h1,h4,mul_le_mul_of_nonneg_left hA hq.le]

-- X=x-j*y, Y=y-0.4*x. The remaining third corner pays m=0.02+j*l.
def Row (s l j q r w target : ℝ) : Prop :=
  Cert (1/50) s (1-2/5*r) (r-j) (1-2/5*w) (w-j) q
    (target-(1/50+j*l)+2/5*(r+w))

theorem rows :
    Row (84/100) 1 0 (38/100) 0 0 1 ∧
    Row (857/1000) (729/1000) (45/1000) (38/100) 0 0 1 ∧
    Row (884/1000) (1/2) (21/100) (385/1000) 0 0 1 ∧
    Row (86/100) (65/100) (17/100) (38/100) 0 0 1 ∧
    Row (872/1000) (65/100) (17/100) (38/100) 0 0 (1007/1000) ∧
    Row (872/1000) (65/100) (17/100) (38/100) (1/10) 0 1 ∧
    Row (872/1000) (65/100) (17/100) (38/100) 0 (1/10) 1 := by
  norm_num [Row,Cert]

theorem applyRow {s l j q r w target a f b g : ℝ}
    (hA : a^2+f^2 ≤ 1/50*a+s*f) (hB : b^2+g^2 ≤ a*b+f*g)
    (hc : Row s l j q r w target) :
    a-j*f+(b-j*g)+(1/50+j*l)+r*(f-2/5*a-2/5)+w*(g-2/5*b-2/5) < target := by
  unfold Row at hc
  linarith only [price hA hB hc]

-- Tetrahedral cone at the point Y=17/20. h is the opposite base value.
noncomputable def tangent (h : ℝ) := (27/68)^3*(4-3*((17/20-h)/(17/15)))
theorem capLine {h : ℝ} (hh : h ≤ 2) :
    tangent h ≤ if h < 2/5 then ((9/20)/(17/20-h))^3 else 1 := by
  split
  next hl =>
    let z := (17/20-h)/(17/15)
    have hz : 0 < z := by unfold z; linarith
    have he : (9/20)/(17/20-h) = 27/68 / z := by
      have hd : 0 < 17/20-h := by linarith
      unfold z
      field_simp
      ring
    rw [he,div_pow]
    change (27/68)^3*(4-3*z) ≤ _
    apply (le_div_iff₀ (by positivity : 0 < z^3)).2
    linarith only [show 0 ≤ (z-1)^2*(3*z^2+2*z+1) by positivity]
  next => unfold tangent; linarith

theorem meanLine : 3/50 < tangent (-17/60) := by norm_num [tangent]

theorem lowPenalty {x y : ℝ} (hx : x ≤ 1/50) (hy : 2/5 < y-2/5*x) :
    x-17/100*y < (1/50+17/100*(65/100))-17/100 := by linarith

theorem incompatible {bad : ℝ} (hcap : 3/50 < bad)
    (hroot : 1 ≤ 1007/1000 - 17/100*bad) : False := by linarith

-- C4(theta) times (1+3*x(direction))/2, w=cos(theta/2).
theorem tandem {w : ℝ} (hw : 0 ≤ w) :
    (1+w)^2*(2-3*w^2)/4 < 747/1000 := by
  linarith only [sq_nonneg (w-19/50),
    mul_nonneg (sq_nonneg (w-19/50)) (show 0 ≤
      3*(w^2+2*(19/50)*w+3*(19/50)^2)+6*(w+2*(19/50)) by positivity),
    sq_nonneg (w-37/100)]

theorem twoSeeds :
    let d : ℚ := 1/5000
    let e : ℚ := 1/100000000
    2*e < (d-e)^2 ∧ 2*(347/1000+d) < 747/1000+3*d ∧
    747/1000+3*d+1/4+e < 998/1000 ∧
    27/64+2*d+2/4+2*e < 998/1000 ∧ (e/2)^3 < 1/2001 := by decide +kernel

theorem single {a f : ℝ} (h : a^2+f^2 ≤ 1/50*a+91/100*f) :
    a < 47/100 := by
  by_contra! bad
  nlinarith [sq_nonneg (f-91/200)]

theorem unused {a f b g : ℝ} (hA : a^2+f^2 ≤ 1/50*a+884/1000*f)
    (hB : b^2+g^2 ≤ a*b+f*g) (hf : 0 ≤ f) :
    a < 47/100 ∧ b < 69/100 := by
  have ha : a < 47/100 := single (f := f) (by linarith)
  have hr : a^2+f^2 ≤ (89/100)^2 := by
    nlinarith [sq_nonneg (a-1/50),sq_nonneg (f-884/1000)]
  refine ⟨ha, ?_⟩
  by_contra! hb
  nlinarith [sq_nonneg (2*g-f)]

-- One actual centered root simplex can pass the relaxed first-moment row.
-- Coordinates scaled by 10000. U is an auxiliary point outside the simplex.
theorem localModel :
    let a : ℤ := 4450
    let f : ℤ := 4600
    let b : ℤ := 5350
    let g : ℤ := 1890
    let t : ℤ := 200
    let u : ℤ := 8712
    let z : ℤ := 100
    a+b+t = 10000 ∧ f+g = 6490 ∧
    a^2+f^2 < t*a+u*f ∧ b^2+g^2+z^2 < a*b+f*g ∧
    (a+10000)*((g*(-z))-z*(-6490))-f*((b+10000)*(-z)-z*(t+10000)) ≠ 0 ∧
    5*u-2*t > 42500 := by decide +kernel

-- Coordinates from C. Mattioni's V14_integer.json, CC BY 4.0.
-- https://doi.org/10.5281/zenodo.24286668, labels 0 and 5 through 9.
-- This is only an axial cross-check using the known centroid.
def reCenter (a b c : ℤ) : ℤ × ℤ × ℤ :=
  (361755324*a+948565765,361755324*b-351349436,361755324*c-24043586)
def axial (a b c : ℤ) : Prop :=
  let R := reCenter (-4) 1000 (-1)
  let V := reCenter a b c
  (-100 : ℤ)*(R.1*V.1+R.2.1*V.2.1+R.2.2*V.2.2) > 27*(R.1^2+R.2.1^2+R.2.2^2)
theorem mattioni :
    axial (-432) (-355) (-11) ∧ axial (-242) (-454) 13 ∧
    axial 181 (-490) (-12) ∧ axial 359 (-426) 12 ∧ axial 518 (-295) (-6) := by
  unfold axial reCenter
  decide +kernel

#print axioms localModel
#print axioms mattioni
#print axioms tandem
#print axioms twoSeeds
#print axioms single
#print axioms unused
#print axioms cosineRows
#print axioms price
#print axioms rows
#print axioms applyRow
#print axioms capLine
#print axioms meanLine
#print axioms lowPenalty
#print axioms incompatible
end CapBudget
