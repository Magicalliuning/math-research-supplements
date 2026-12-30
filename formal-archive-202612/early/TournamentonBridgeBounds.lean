import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Scalar estimates for joining rooted paths across a short tournamenton chain. -/

namespace TournamentonBridge

def R : ℚ := 203 / 500

/-- Upper square root rounded to the next multiple of `1 / 100000`. The
certificate below separately checks the sign and square of every bound used. -/
def sqrtUp (x : ℚ) : ℚ :=
  ((Nat.sqrt (x.num.natAbs * 100000^2 / x.den) + 1 : ℕ) : ℚ) / 100000

inductive Regime where
  | two | three | four | five | long

def loss : Regime → ℚ
  | .two => 1
  | .three | .four => 2
  | .five => 3 - R
  | .long => 59 / 20

def domain (n : Regime) : ℚ :=
  match n with
  | .two | .three => 1 / 3
  | _ => 1 / (2 * loss n)

/-- Bounds for the mean, second moment and maximum of the residual in the
weighted fourth-moment estimate. `rad` is the radicand used in its maximum. -/
structure Residual where
  mean : ℚ
  second : ℚ
  shift : ℚ
  rad : ℚ

def residual (n : Regime) (l h root : ℚ) : Residual :=
  match n with
  | .two => ⟨0, R-l+root/2, h, h⟩
  | .three => ⟨R, R*(1+R)-l+(1+R)*root/2+2*h*R, h, (1+R)*h⟩
  | .four | .five | .long =>
    let c := loss n
    let g := match n with
      | .four => 1-(2-R)*l
      | .five => (1-2*l)^2
      | _ => 1
    let b := g+c^2*h
    let m := match n with
      | .four => -1+2*R+h
      | _ => -1/2+2*(R-l)/(1-R^2)+c*h
    ⟨m, (R+root/2)*b, 0, h*b⟩

def bin (n : Regime) (i : Nat) : Bool :=
  let c := loss n
  let l := domain n * i / 96
  let h := domain n * ((i+1 : ℕ) : ℚ) / 96
  let root := sqrtUp h
  let e := residual n l h root
  let z := sqrtUp e.rad
  let v := e.shift + z
  let m := 1-c*h
  let M := 1-c*l
  decide (0 ≤ root ∧ h ≤ root^2 ∧ 0 ≤ z ∧ e.rad ≤ z^2 ∧ 0 ≤ m ∧
    4*M^3*max 0 e.mean + (6*M^2+4*M*v+v^2)*e.second ≤ c*(1+m+m^2+m^3))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem all_weighted_path_bounds :
    [Regime.two, .three, .four, .five, .long].all (fun n => (List.range 96).all (bin n)) =
      true := by decide +kernel

theorem cubic_margin : (1/2 : ℚ) + 3/2*R*(319/500) + R/6 < 1 := by norm_num [R]

theorem fourth_margin : R^2 + (1+319/500+R)/4 - (3-R)/32 < 3/5 := by norm_num [R]

theorem block_margin : (1 : ℚ) < (3-R)*(2/5) ∧ (3/5)*(319/500)+1/5 < (3/5 : ℚ) := by
  norm_num [R]

end TournamentonBridge

namespace TournamentonSpiderEndpoint

private def R : ℚ := 203 / 500
private def Q : ℚ := 1 - R

/-- Upper Taylor polynomial for `(exp (p*t) - 1 - p*t)/(p*t²)` on the
range used below, where the ratios in the tail are at most one half. -/
def upperT (p t : ℚ) : ℚ :=
  p * (((List.range 8).map fun j => (p*t)^j / (Nat.factorial (j+2) : ℚ)).sum +
    2*(p*t)^8/(Nat.factorial 10 : ℚ))

def ordinary : Bool :=
  let a : ℚ := 143/100
  decide (45/100+R*a^2*upperT 4 (358/1000) < 331/100 ∧
    45/100+R*a^2*upperT 4 (629/1000) < 512/100 ∧
    R*(1+R)*upperT 4 (54/100) < 275/100 ∧ R^2*upperT 4 (37/100) < 58/100 ∧
    upperT 2 (469/1000) < 141/100)

def splitBin (row : Nat × ℚ × ℚ × ℚ) : Bool :=
  let i : ℚ := row.1
  let t := row.2.1
  let bound := row.2.2.1
  let margin := row.2.2.2
  let l := i/16
  let h := (i+1)/16
  let b := fun x : ℚ => 1/4+(2+R)*R-(1+R)*x
  decide (h*b h ≤ t^2 ∧ upperT 4 t ≤ bound ∧
    margin < 1+Q*(R+1/2)+(1+R)*l-R*b l*bound)

theorem endpoint_exponential_comparisons : ordinary &&
    ([(0,268/1000,3,43/1000),(1,363/1000,348/100,16/1000),
      (2,426/1000,386/100,66/1000),(3,469/1000,418/100,167/1000)].all splitBin) =
    true := by decide +kernel

/-- On `[-1,1]` the derivative has modulus at most 13. The mesh spacing
is `1/256`, so this finite check bounds the polynomial throughout. -/
def quarticBin (i : Nat) : Bool :=
  let x : ℚ := i / 256 - 1
  decide (|1-2*x-2*x^2+x^3+x^4|+13/256 ≤ 3/2)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem coefficient_mesh : (List.range 512).all quarticBin = true := by decide +kernel

/-- Rounding the cubic coefficient down preserves the two concave lower bounds. -/
theorem terminal_arm_rounding :
    36 * R < (3824 / 1000 : ℚ)^2 ∧
    (1898 + 1518 - 436 - 2824 : ℚ) / 1000 = 156 / 1000 ∧
    (1594 + 1037 * (7/8) - 436 * (7/8)^2 - 2824 * (7/8)^3 : ℚ) / 1000 =
      275703125 / 1000000000 := by
  norm_num [R]

private def armLoss (c : ℚ) : ℚ := 62 * (513/1000 - c - c^2/2)

theorem long_arm_comparisons :
    (1 - 49/2048 : ℚ)^2 < 953/1000 ∧
    2*(1+R)/63 < (212/1000)^2 ∧
    1/(armLoss (212/1000)-1/2) < 60/1000 ∧
    1/(armLoss (60/1000)-1/2) < 37/1000 ∧
    1/(armLoss (37/1000)-1/2) < 35/1000 ∧
    59/2 < armLoss (35/1000) ∧
    (55 : ℚ) < 29*(2-35/1000)-2*638/1000-4235/10000 ∧
    (953/1000 : ℚ)*(2035/1000)^2*(4235/10000) < 1672/1000 ∧
    (953/1000 : ℚ)*(1+1/116)^2 < 1-3049/100000 ∧
    (1672/1000 : ℚ) < 55*3049/100000 := by
  norm_num [R, armLoss]

theorem short_arm_small_variance_comparisons :
    (638/1000 : ℚ) + 3/10^6 + 28/10000 < 645/1000 ∧
    (468/1000 : ℚ) < 2-2*(6/5)*(638/1000)-(6/5)/10^6 ∧
    (6/5 : ℚ)*R + 9/10^6 < 489/1000 ∧
    (489/1000 : ℚ)^2 < (468/1000)*(1-(645/1000)^2) := by
  norm_num [R]

private def centralMargin (s j margin : ℚ) : Bool :=
  let e : ℚ := 1/16
  let r : ℚ := 637/1000
  let η := e/2+e^2
  let d := R+e*(1+e)^2/2+2*η+s*e*(R+η)
  let v := (R*s+e*(1+e)*(1+r*s))^2+η*(1+r*s+s*e)^2
  decide (d < 545/1000 ∧ margin < (1-d)*j-v)

theorem central_arm_variance_256 :
    centralMargin 1 (1-1/16) (65/1000) &&
    centralMargin (119/100) (2-2*R-(119/100)/16) (29/1000) &&
    centralMargin 1 (3-R-2*(637/1000)-1/16) (213/1000) = true := by
  decide +kernel

end TournamentonSpiderEndpoint

namespace TournamentonLeafExtension

/-- Integrate a normalized outgoing edge. The two blocks have masses 1/4
and 3/4. The forward tournament sends the cross edge from the smaller block. -/
private def step (reverse : Bool) (f : ℚ × ℚ) : ℚ × ℚ :=
  if reverse then (f.1/4, f.1/2 + 3*f.2/4)
  else (f.1/4 + 3*f.2/2, 3*f.2/4)

private def product (f g : ℚ × ℚ) : ℚ × ℚ := (f.1*g.1, f.2*g.2)

private def mean (f : ℚ × ℚ) : ℚ := (f.1+3*f.2)/4

/-- Root the path a→b←c←d at c. -/
private def rootMessage (reverse : Bool) : ℚ × ℚ :=
  let incoming := step (!reverse) (1,1)
  product incoming (step reverse incoming)

private def extended (reverse outgoingLeaf : Bool) : ℚ :=
  let leaf := step (if outgoingLeaf then reverse else !reverse) (1,1)
  mean (product (rootMessage reverse) leaf)

theorem fixed_path_leaf_obstruction :
    mean (rootMessage false) = 1 ∧ mean (rootMessage true) = 1 ∧
    extended false false = 289/256 ∧ extended true true = 271/256 ∧
    (1 : ℚ) < 289/256 ∧ (1 : ℚ) < 271/256 := by
  decide +kernel

/-- The same obstruction occurs for arbitrarily small positive cross-block bias. -/
theorem weak_bias_excess (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    0 < 3*s^3/32 + 9*s^4/256 ∧ 0 < 3*s^3/32 - 9*s^4/256 := by
  constructor
  · positivity
  · have h : 0 < s^3 * (24-9*s) := mul_pos (by positivity) (by linarith)
    linarith

end TournamentonLeafExtension

namespace TournamentonThreeEven

private def r : ℚ := 637/1000
private def R : ℚ := 203/500
private def e : ℚ := 289/500
private def m : ℚ := 199/250
private def c : ℚ := 259/1000
private def pairCost : ℚ := R + r*e

/-- Rational bounds for the branch recursion, including the shortest allowed arms. -/
theorem branch_rounding :
    r^2 < R ∧ r^3 < c ∧ (1:ℚ)/3 < e^2 ∧ m < 1-(61:ℚ)/300 ∧
    (61:ℚ)/100 < 3/4-R/3 := by
  norm_num [r,R,e,m,c]

/-- Costs are divided by the square of the mean bound in the first regime,
and by the mean bound in the second regime. -/
theorem central_product_comparisons :
    e*(r+R+c)+2*r*c+pairCost/m*(r*R+r*c+R*c)+R*e/m^2*r*R*c < 163/100 ∧
    (r+R)*(e+pairCost)+r*R*(pairCost+R*e)/m < 174/100 ∧
    (1:ℚ)/20 < (3*(61:ℚ)/100-163/100)*m^2 ∧
    (1:ℚ)/20 < (2*(61:ℚ)/100+m*(3/4)-174/100)*m := by
  norm_num [r,R,e,m,c,pairCost]

end TournamentonThreeEven

namespace TournamentonHairyEndpoint

open MeasureTheory

/-- One leaf opposite a core edge controls its cross term at every root value. -/
theorem opposite_leaf_step (p z h : ℝ) (hp : 0 < p) :
    (1-z)*(p*(1+z)+h) ≤ p+h+h^2/(4*p) := by
  have hcross : (1-z)*(p*(1+z)+h)-(p+h) ≤ h^2/(4*p) := by
    apply (le_div_iff₀ (show 0 < 4*p by positivity)).2
    nlinarith only [sq_nonneg (2*p*z+h)]
  linarith only [hcross]

private theorem pointwise_fourth (b h v : ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hh : |h| ≤ v) :
    (b+h/2)^4 ≤ b^4+2*b^3*h+(3/2+v/2+v^2/16)*h^2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  have hv := (abs_nonneg h).trans hh
  have hbh : b*h ≤ v := (mul_le_mul_of_nonneg_left hu hb).trans
    (by simpa using mul_le_mul_of_nonneg_right hb' hv)
  have hp : 0 ≤ (v-h)*(v+h) := mul_nonneg (sub_nonneg.mpr hu) (by linarith)
  have hsq : h^2 ≤ v^2 := by nlinarith only [hp]
  have hc : 3/2*b^2+b*h/2+h^2/16 ≤ 3/2+v/2+v^2/16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') hb]
  nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg h)]

/-- Fourth moment under the endpoint probability measure, with an explicit
linear term so that a strictly negative first moment is retained. -/
theorem weighted_fourth {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (h : α → ℝ) (b v : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hh : ∀ᵐ x ∂μ, |h x| ≤ v) (h1 : Integrable h μ)
    (h2 : Integrable (fun x => h x^2) μ) :
    (∫ x, (b+h x/2)^4 ∂μ) ≤ b^4+2*b^3*(∫ x, h x ∂μ)+
        (3/2+v/2+v^2/16)*(∫ x, h x^2 ∂μ) := by
  let c := 3/2+v/2+v^2/16
  have hi : Integrable (fun x => b^4+2*b^3*h x) μ :=
    (integrable_const (μ := μ) (b^4)).add (h1.const_mul (2*b^3))
  calc
    _ ≤ ∫ x, (b^4+2*b^3*h x+c*h x^2) ∂μ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x => by positivity
      · exact hi.add (h2.const_mul c)
      · filter_upwards [hh] with x hx using pointwise_fourth b (h x) v hb hb' hx
    _ = _ := by
      rw [integral_add hi (h2.const_mul c), integral_add (integrable_const _) (h1.const_mul _),
        integral_const_mul, integral_const_mul]
      simp [c]

private def r : ℚ := 637/1000
private def R : ℚ := 203/500
private def e : ℚ := 289/500
private def m : ℚ := 199/250

/-- Weighted fourth moment after pairing two nonnegative arm functions. -/
private def cost (a : ℚ) : ℚ :=
  (R+e/2)*a^2*(3/2+a*e/2+(a*e)^2/16)

theorem two_arm_endpoint_margins :
    cost (r+R) < 61/100*(1+m+m^2+m^3) ∧
    1+R/m^2 ≤ (1+R/m)^2 ∧ cost (1+R/m) < 2+2*(61:ℚ)/100 := by
  norm_num [cost,r,R,e,m]

theorem five_terminal_hull_margins :
    136/100-R/2-(1+R)*R/4 > 1 ∧
    (1+R)*R/(4*(2/3)*(1-R)) < 361/1000 ∧
    (1+4*R)*R < (1033/1000)^2 ∧
    (R+e/2)*(3/2+e*(1033/1000)/2+(e*(1033/1000))^2/16) < 127/100 ∧
    2+(127/100)*(1+4*R) < 534/100 ∧
    244/100-(534/100)*R > 27/100 ∧
    22/100-R^2 > 55/1000 := by
  norm_num [R,e]

theorem even_group_margins :
    1+R*(1+1/(1-R))^2 < 393/100 ∧
    1/2+(116/100:ℚ)/(6*(1-116/400)) < 78/100 ∧
    1/2+(142/100:ℚ)/(6*(1-142/400)) < 87/100 ∧
    2*R/(898/1000)+4*(611/1000)*(160/100)*(78/100)/(898/1000)^2 < 470/100 ∧
    2*(240/1000:ℚ)/m+4*(695/1000)*(945/1000)*(87/100)/m^2 < 422/100 := by
  norm_num [R,m]

end TournamentonHairyEndpoint

namespace TournamentonDirectedPathDecay

theorem geometric_majorant (x : ℝ) (hx' : x ≤ 1/3) :
    2*(1+x/2)*(203/500-x) ≤ (1-x/2)^4-(203/500:ℝ)^2 := by
  have hc : 0 ≤ x^2*(1/3-x) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx')
  nlinarith only [hc, sq_nonneg (x-609/7000), sq_nonneg (x^2)]

theorem short_enough_prefixes :
    4*(511/512:ℚ)^710 ≤ 1 ∧ 8*(511/512:ℚ)^1064 ≤ 1 := by
  decide +kernel

private def flipBin (i : Nat) : Bool :=
  let R : ℚ := 203/500
  let l : ℚ := i/384
  let h : ℚ := ((i+1 : Nat) : ℚ)/384
  let b := 1-h/2
  let B := 1-l/2
  let t := R^2/b^4
  let tl := R^2/B^4
  let total := 2/b^2*(1+h/b)*(1+(1-l/R)*t*(5-t)/(1-t)^2)
  let u := 2/B^2*(1-h/R)*tl/(1-tl)
  let v := 2/B^2+u
  let gain := fun a : ℚ => l*a^2/(2*(1+2*l*a/3))
  decide (0 < b ∧ 0 ≤ tl ∧ t < 1 ∧ 0 ≤ u ∧
    total-gain v-gain (u+l*v/B) < 11*(1/2+l/8)-1/200)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem eleven_edges_per_flip : (List.range 128).all flipBin = true := by decide +kernel

private def ordinaryFourthBin (mode i : Nat) : Bool :=
  let R : ℚ := 203/500
  let denom : ℚ := if mode == 2 then 96 else 128
  let l : ℚ := i/denom
  let h : ℚ := ((i+1 : Nat) : ℚ)/denom
  let ul : ℚ := if mode == 0 then 0 else R-h
  let uh : ℚ := if mode == 0 then 0 else R-l
  let loss := if mode == 2 then 4-2*R-h else 3-h-uh
  let z := if mode == 2 then 1-(4-2*R-l)*h else 1-(3-l-ul)*h
  let cost := if mode == 2 then 11*(1-(3-R)*l)^2
    else 11*(1-2*l)^2*((1-2*l)^2-(1-2*h-h^2)*ul)
  decide (0 ≤ z ∧ loss*(1+z+z^2+z^3)-cost > 1/2)

theorem ordinary_fourth_from_four :
    (List.range 3).all (fun mode => (List.range 32).all (ordinaryFourthBin mode)) = true := by
  decide +kernel

theorem three_edges_fourth_counterexample :
    (1/100:ℚ)*(1960399/1000000)^4+(99/100)*(970299/1000000)^4 > 1+1/40 := by
  norm_num

theorem three_edges_third_moment_margin (x : ℝ) (hx : 0 ≤ x) :
    (1-2*x)^3+(4-6*x)*x ≤ 1-7*x/8 := by
  nlinarith only [mul_nonneg hx (sq_nonneg (x-(3:ℝ)/8))]

end TournamentonDirectedPathDecay

namespace TournamentonPeripheralTransfer

/-- Scalar estimate for two equally oriented arms and an opposite leaf.
The signed row degree is `d`. Rowwise Cauchy–Schwarz supplies `hrow`. -/
theorem opposite_leaf_square (d h q E : ℝ) (hd : -1 ≤ d) (hE : 0 ≤ E)
    (hrow : h^2 ≤ (1-d^2)*E) :
    (1-d)*(q*(1+d)+h/2)^2 ≤ q^2*(1+d)+q*h+(1-d)*E/4 := by
  by_cases hend : d = -1
  · subst d
    have hz : h = 0 := by nlinarith only [hrow, sq_nonneg h]
    subst h
    nlinarith only [hE]
  · have hpos : 0 < 4*(1+d) := by grind
    by_contra! hfail
    have hneg := mul_neg_of_pos_of_neg hpos (sub_neg.mpr hfail)
    nlinarith only [hneg, hrow, sq_nonneg (d*(2*q*(1+d)+h))]

/-- The majority pair has total perturbation `H-z`, and the other arm has
perturbation `z`.  This keeps the linear cost bounded near a zero row. -/
theorem three_arm_product (d z H : ℝ) (hd : -1 ≤ d) (hH : 0 ≤ H) :
    (1-d+z)*(1+d+(H-z)/2)^2 ≤
      1+d+(1-d+z)*(z^2+H^2)/4+(1+z/4)^2*H := by
  have hpos : 0 ≤ 1+d := by linarith
  nlinarith only [mul_nonneg hpos (sq_nonneg (d-z)),
    mul_nonneg hH (sq_nonneg ((1-d+z)-(1+d-z/2)))]

end TournamentonPeripheralTransfer

namespace TournamentonBinaryTransfer

private noncomputable abbrev R : ℝ := 203/500

/-- Local variance cost of a bare fork followed by an optionally leaf-decorated internal vertex. -/
theorem decorated_cost (x m z P Q : ℝ) (hx' : x ≤ 1/3)
    (hm : 41/50 ≤ m) (hz : 0 ≤ z) (hP : 0 ≤ P) (hP' : P ≤ 2)
    (hQ : -z ≤ Q) (hQ' : Q ≤ 1+R) :
    -m*P + (1+R/(1-x))*P^2/4 ≤ 0 ∧
    (1+R/(1-x))*Q^2/4-m*Q ≤ (1+R/(1-x))*z^2/4+m*z := by
  have hpos : 0 < 1-x := by linarith
  have hcap : R/(1-x) ≤ 3*R/2 := (div_le_iff₀ hpos).mpr (by dsimp [R]; linarith)
  have hd : 0 ≤ 1+R/(1-x) := by positivity
  constructor
  · have hp := mul_le_mul_of_nonneg_right hP' hd
    have hfac : (1+R/(1-x))*P/4-m ≤ 0 := by dsimp [R] at *; linarith
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hP hfac]
  · have ht : Q-z ≤ 1+R := by linarith
    have hh := mul_le_mul_of_nonneg_left ht hd
    have hb : (1+R/(1-x))*(Q-z)/4-m ≤ 0 := by dsimp [R] at *; linarith
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ Q+z by linarith) hb]

/-- The two input classes have a uniform margin of nine thousandths of the variance. -/
theorem decorated_scalar (x c z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/3)
    (regime : (c = 539/1000 ∧ z = 1) ∨ (c = 13/25 ∧ z = (1+2*R)/2)) :
    (1-c*x)^2+x*(R-x)*((1+R/(1-x))*z^2/4+(1-c*x)*z)+(9/1000)*x ≤ 1-(13/25)*x := by
  have hpos : 0 < 1-x := by linarith
  have hratio : (R-x)/(1-x) ≤ R := (div_le_iff₀ hpos).mpr (by dsimp [R]; linarith)
  have hw : (R-x)*(1+R/(1-x)) ≤ R*(1+R) := calc
    _ = R-x+R*((R-x)/(1-x)) := by ring
    _ ≤ _ := by dsimp [R] at *; linarith
  have hRX : 0 ≤ R-x := by dsimp [R]; linarith
  rcases regime with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    dsimp [R] at * <;>
    nlinarith [mul_nonneg hx hRX, mul_nonneg hx (mul_nonneg hx hRX),
      mul_nonneg hx (sub_nonneg.mpr hw)]

end TournamentonBinaryTransfer

namespace TournamentonDisjointSupport
open MeasureTheory
open scoped ENNReal NNReal

/-- The scalar inequality allocating the excess of a crossing pair to its smaller square. -/
theorem smaller_square (a b : ℝ) :
    2 * Real.sqrt 2 * a * b ≤ a^2+b^2+min (a^2) (b^2) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rcases le_total (a^2) (b^2) with hab | hba
  · rw [min_eq_left hab]
    nlinarith only [sq_nonneg (Real.sqrt 2*a-b),
      congrArg (fun t : ℝ => t*a^2) hs]
  · rw [min_eq_right hba]
    nlinarith only [sq_nonneg (a-Real.sqrt 2*b),
      congrArg (fun t : ℝ => t*b^2) hs]

private def tail {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (t : ℝ) : ℝ≥0∞ :=
  μ {a | t < f a}

private theorem tail_measurable {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    Measurable (tail μ f) := by
  apply Antitone.measurable
  intro a b hab
  exact measure_mono fun _ hx => lt_of_le_of_lt hab hx

private theorem min_layer {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (g : β → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    (∫⁻ p, ENNReal.ofReal (min (f p.1) (g p.2)) ∂μ.prod ν) =
      ∫⁻ t in Set.Ioi (0:ℝ), tail μ f t * tail ν g t := by
  rw [lintegral_eq_lintegral_meas_lt (μ.prod ν)
    (Filter.Eventually.of_forall fun p : α × β => le_min (hf0 p.1) (hg0 p.2))
    ((hf.comp measurable_fst).min (hg.comp measurable_snd)).aemeasurable]
  apply lintegral_congr
  intro t
  have he : {p : α × β | t < min (f p.1) (g p.2)} =
      {a | t < f a} ×ˢ {b | t < g b} := by ext p; simp
  rw [he, Measure.prod_prod]
  rfl

/-- The layer-cake inequality for a pair of arbitrary finite measure spaces. -/
theorem cross_min_le_diagonal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (g : β → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    2*(∫⁻ p, ENNReal.ofReal (min (f p.1) (g p.2)) ∂μ.prod ν) ≤
      (∫⁻ p, ENNReal.ofReal (min (f p.1) (f p.2)) ∂μ.prod μ) +
      (∫⁻ p, ENNReal.ofReal (min (g p.1) (g p.2)) ∂ν.prod ν) := by
  rw [min_layer μ ν f g hf hg hf0 hg0, min_layer μ μ f f hf hf hf0 hf0,
    min_layer ν ν g g hg hg hg0 hg0, ← lintegral_const_mul (2 : ℝ≥0∞) (show Measurable (fun t => tail μ f t * tail ν g t) from
      (tail_measurable μ f).mul (tail_measurable ν g)),
    ← lintegral_add_left (show Measurable (fun t => tail μ f t * tail μ f t) from
      (tail_measurable μ f).mul (tail_measurable μ f))]
  apply lintegral_mono
  intro t
  have h₁ : tail μ f t ≠ ∞ := measure_ne_top _ _
  have h₂ : tail ν g t ≠ ∞ := measure_ne_top _ _
  lift tail μ f t to ℝ≥0 using h₁ with a
  lift tail ν g t to ℝ≥0 using h₂ with b
  exact_mod_cast (show 2*(a*b) ≤ a*a+b*b by nlinarith [sq_nonneg ((a:ℝ)-(b:ℝ))])

/-- A tournament kernel pays for the diagonal layer-cake term from the source margin. -/
theorem diagonal_min_le_source {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (k : α × α → ℝ≥0∞) (f : α → ℝ≥0∞)
    (hk : Measurable k) (hf : Measurable f)
    (hsym : ∀ᵐ p ∂μ.prod μ, k p+k p.swap=2) :
    (∫⁻ p, min (f p.1) (f p.2) ∂μ.prod μ) ≤ ∫⁻ p, k p*f p.1 ∂μ.prod μ := by
  let m := fun p : α × α => min (f p.1) (f p.2)
  have hm : Measurable m := (hf.comp measurable_fst).min (hf.comp measurable_snd)
  have hswap : (∫⁻ p, k p.swap*m p ∂μ.prod μ) = ∫⁻ p, k p*m p ∂μ.prod μ := by
    simpa [m, min_comm] using
      (lintegral_prod_swap (μ := μ) (ν := μ) (fun p => k p*m p))
  have he : (2:ℝ≥0∞)*(∫⁻ p, m p ∂μ.prod μ) = 2*(∫⁻ p, k p*m p ∂μ.prod μ) := calc
    _ = ∫⁻ p, 2*m p ∂μ.prod μ := (lintegral_const_mul 2 hm).symm
    _ = ∫⁻ p, k p*m p+k p.swap*m p ∂μ.prod μ := by
      apply lintegral_congr_ae
      filter_upwards [hsym] with p hp
      rw [← add_mul, hp]
    _ = _ := by rw [lintegral_add_left (show Measurable (fun p => k p*m p) from hk.mul hm), hswap, two_mul]
  have hh := congrArg (fun u : ℝ≥0∞ => (2:ℝ≥0∞)⁻¹*u) he
  simp only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞), one_mul] at hh
  exact hh.le.trans (lintegral_mono fun p => mul_le_mul_right (min_le_left _ _) _)


/-- Bilinear estimate for two disjoint vertex classes. Each same-class kernel is
read at the endpoint at which its test function is evaluated. -/
theorem disjoint_rectangle {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (g : β → ℝ) (hf : Measurable f) (hg : Measurable g)
    (k : α × β → ℝ≥0∞) (kA : α × α → ℝ≥0∞) (kB : β × β → ℝ≥0∞)
    (hk : Measurable k) (hA : Measurable kA) (hB : Measurable kB)
    (hk2 : ∀ᵐ p ∂μ.prod ν, k p ≤ 2)
    (hsA : ∀ᵐ p ∂μ.prod μ, kA p+kA p.swap=2)
    (hsB : ∀ᵐ p ∂ν.prod ν, kB p+kB p.swap=2) :
    (∫⁻ p, k p*ENNReal.ofReal (2*Real.sqrt 2*f p.1*g p.2) ∂μ.prod ν) ≤
      (∫⁻ p, k p*ENNReal.ofReal ((f p.1)^2+(g p.2)^2) ∂μ.prod ν) +
      ((∫⁻ p, kA p*ENNReal.ofReal ((f p.1)^2) ∂μ.prod μ) +
       (∫⁻ p, kB p*ENNReal.ofReal ((g p.1)^2) ∂ν.prod ν)) := by
  let m := fun p : α × β => ENNReal.ofReal (min ((f p.1)^2) ((g p.2)^2))
  let s := fun p : α × β => ENNReal.ofReal ((f p.1)^2+(g p.2)^2)
  have hm : Measurable m := (((hf.comp measurable_fst).pow_const 2).min
    ((hg.comp measurable_snd).pow_const 2)).ennreal_ofReal
  have hs : Measurable s := (((hf.comp measurable_fst).pow_const 2).add
    ((hg.comp measurable_snd).pow_const 2)).ennreal_ofReal
  have ha := diagonal_min_le_source μ kA (fun a => ENNReal.ofReal ((f a)^2)) hA
    ((hf.pow_const 2).ennreal_ofReal) hsA
  have hb := diagonal_min_le_source ν kB (fun b => ENNReal.ofReal ((g b)^2)) hB
    ((hg.pow_const 2).ennreal_ofReal) hsB
  have hmins := cross_min_le_diagonal μ ν (fun a => (f a)^2) (fun b => (g b)^2)
    (hf.pow_const 2) (hg.pow_const 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  calc
    _ ≤ ∫⁻ p, k p*s p+2*m p ∂μ.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [hk2] with p hp
      calc
        _ ≤ k p*(s p+m p) := by
          apply mul_le_mul_right
          dsimp [s,m]
          rw [← ENNReal.ofReal_add (by positivity) (le_min (sq_nonneg _) (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (smaller_square _ _)
        _ ≤ _ := by rw [mul_add]; gcongr
    _ = (∫⁻ p, k p*s p ∂μ.prod ν)+2*(∫⁻ p, m p ∂μ.prod ν) := by
      rw [lintegral_add_left (show Measurable (fun p => k p*s p) from hk.mul hs),
        lintegral_const_mul 2 hm]
    _ ≤ _ := by
      apply add_le_add_right
      apply hmins.trans
      simpa only [ENNReal.ofReal_min] using add_le_add ha hb

end TournamentonDisjointSupport

namespace TournamentonOrderedFork

/-- The bare and decorated fork coefficients both lie between the two path updates. -/
theorem ordered_coefficients (x u z : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1 / 3)
    (hu1 : x+u ≤ 203 / 500) 
    (hz1 : z ≤ 203 / 500) (htrace : 2*(x+z) ≤ 1) :
    z ≤ x+z ∧ x+z ≤ (1-x/2)^2-x*u/4-(1-x/2)*z ∧
    (1-x/2)^2-x*u/4-(1-x/2)*z ≤ 1-539*x/1000-z-x*u/3 ∧
    (1-x/2)^2+x*u/4 ≤ 1-539*x/1000 := by
  constructor
  · linarith
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1+(1-x/2) by linarith) (show 0 ≤ 1/2-x-z by linarith),
      mul_nonneg hx (show 0 ≤ 1-x-u by linarith)]
  constructor
  · nlinarith [mul_nonneg hx (show 0 ≤ 461/1000-x/4-u/12-z/2 by linarith)]
  · nlinarith [mul_nonneg hx (show 0 ≤ 461/1000-(x+u)/4 by linarith)]

/-- A uniform bound for the square left by the arithmetic mean of the two arms. -/
theorem bare_square_budget (x u e g : ℝ) (hx1 : x ≤ 1/3)
    (hu1 : x+u ≤ 203/500) (he : 0 ≤ e) (hg : 0 ≤ g)
    (he2 : e^2=x) (hg2 : g^2=x+u) :
    (e+g)^2/4 ≤ 461/1000 := by
  have he' : e ≤ 3/5 := by nlinarith
  have hg' : g ≤ 13/20 := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ 5/4-(e+g) by linarith)
    (show 0 ≤ 5/4+(e+g) by linarith)]

/-- Outward rational bounds for both possible leading letters of the real coefficient. -/
def complementBin (i : ℕ) : Bool :=
  let low : ℚ := i/48
  let high : ℚ := (i+1)/48
  let e := TournamentonBridge.sqrtUp high
  let u := TournamentonBridge.R-low
  let a := 1-(539/1000+2/3)*high
  let z := min TournamentonBridge.R (1/2-low)+high*u/3
  decide (0 ≤ e ∧ high ≤ e^2 ∧ 0 < a ∧
    (e+high/3)*u ≤ 1/8 ∧ z/(4*a)+(e+high/3)/3 ≤ 1/3)

theorem complement_mesh : (List.range 16).all complementBin = true := by decide +kernel

/-- The extra seed for a fork with a bare two-edge and a bare three-edge arm. -/
theorem middle_seed (x u z m : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hu' : u ≤ 203/500) (hz : 0 ≤ z) (hzm : z ≤ m)
    (hm : m = 1-539*x/1000) :
    z ≤ m*(z+539*x/1000+x*u/3) ∧ m*(z+539*x/1000+x*u/3) ≤ z+x := by
  have hm0 : 0 ≤ m := by linarith
  have hmu : 0 ≤ m*u := mul_nonneg hm0 hu
  constructor
  · nlinarith [mul_nonneg hx (show 0 ≤ 539/1000*(m-z)+m*u/3 by nlinarith),
      congrArg (fun a : ℝ => a*z) hm]
  · have hinner : 0 ≤ z+539*x/1000+x*u/3 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show m ≤ 1 by linarith) hinner
    nlinarith [mul_nonneg hx (show 0 ≤ 1-539/1000-u/3 by linarith)]

/-- Pointwise spectral estimate for the decorated unit and bare four-edge fork. -/
theorem bare_four_point (m z d : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2*m-1)
    (hd : 0 ≤ d) (hd' : d ≤ m-z) :
    z^2+z*d^2 ≤ m^2*z := by
  have hsq : d^2 ≤ (m-z)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ m-z-d by linarith) (show 0 ≤ m-z+d by linarith)]
  nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 2*m-1-z by linarith),
    mul_le_mul_of_nonneg_left hsq hz]

/-- The integrated spectral estimate pays the square cost of the fork. -/
theorem bare_four_budget (x u m : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/3)
    (hu : 0 ≤ u) (hu' : u ≤ 203/500) (hm : 82/100 ≤ m) (hm' : m ≤ 1) :
    m^2+2*x*u/3+x^2*u/9 ≤ 4*m/3 := by
  have hxu := mul_le_mul_of_nonneg_right hx' hu
  have hx2 : x^2 ≤ 1/9 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/3-x by linarith) (show 0 ≤ 1/3+x by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hx2 hu,
    mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ 1-m by linarith)]

/-- Either of the two word-sum regimes gives a fixed comparison with the short arm. -/
theorem variable_three_arm (x m z q l a : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/3)
    (hm : m = 1-539*x/1000) (hz : 0 ≤ z) (hz' : z ≤ 203/500)
    (hl : l ≤ 656*x/1000) (ha : m^2-l-m*z*q ≤ a) (ha' : a ≤ m^2-m*z*q) :
    (q ≤ 1 → 1-2*x-z ≤ a) ∧ (1-675*x/1000 ≤ q → a ≤ 1-z) := by
  have hm0 : 0 ≤ m := by linarith
  have hm1 : m ≤ 1 := by linarith
  have hmz := mul_nonneg hm0 hz
  have hmz' : m*z ≤ z := by nlinarith [mul_nonneg (show 0 ≤ 1-m by linarith) hz]
  have hid : 1-m^2 = 539*x/1000*(1+m) := by rw [hm]; ring
  have hiz : (1-m)*z = 539*x/1000*z := by rw [hm]; ring
  constructor
  · intro hq
    have hprod := mul_le_mul_of_nonneg_left hq hmz
    nlinarith [sq_nonneg (1-m)]
  · intro hq
    have hprod := mul_le_mul_of_nonneg_left hq hmz
    have hgap : 0 ≤ 539/1000*(1+m-z)-675/1000*(m*z) := by linarith
    nlinarith [mul_nonneg hx hgap]

/-- Outward bounds for the three-edge arm and the bare two-edge arm. -/
def shortWordBin (i : ℕ) : Bool :=
  let lo : ℚ := i/384
  let hi : ℚ := (i+1)/384
  let r := TournamentonBridge.R
  let c : ℚ := 539/1000
  let a := 1-hi
  let u := r-lo
  let m := 1-c*hi
  let cap := 1-c*lo
  let e := TournamentonBridge.sqrtUp hi
  let g := TournamentonBridge.sqrtUp (r*u)
  let d := (1+c)*g+u/3
  let q := (1+u/3)^2*u
  let b := TournamentonBridge.sqrtUp (1+u)
  let low := TournamentonBridge.sqrtUp ((cap+d)^2+q)
  let high := TournamentonBridge.sqrtUp (d^2+q)
  let one := TournamentonBridge.sqrtUp (c^2+q)
  decide (0 < a ∧ 0 < m ∧ 0 ≤ e ∧ hi ≤ e^2 ∧ 0 ≤ g ∧ r*u ≤ g^2 ∧
    0 ≤ b ∧ 1+u ≤ b^2 ∧ 0 ≤ low ∧ (cap+d)^2+q ≤ low^2 ∧
    0 ≤ high ∧ d^2+q ≤ high^2 ∧ 0 ≤ one ∧ c^2+q ≤ one^2 ∧
    e*(1+u/3)*b+(hi*(1+u/3)+cap*u)/(4*a)+max 0 (1/(4*a)-1/3) ≤ m ∧
    e*low+hi*(cap+(1+c)*u+u/3)/4+cap*u/(4*a) ≤ m ∧
    e*high+(cap^2*(1+r)*u+(hi*u/3)^2)/(4*a*m) ≤ m ∧
    e*one+(c*hi+cap^2*u)/(4*a*m)+max 0 (1/(4*a*m)-1/3) ≤ m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem short_word_mesh : (List.range 128).all shortWordBin = true := by decide +kernel

/-- The square and real-coefficient clipping costs for the mixed cost-five arm. -/
def fiveArmBin (i : ℕ) : Bool :=
  let lo : ℚ := i/192
  let hi : ℚ := (i+1)/192
  let a := 1-3*lo/4
  let u := TournamentonBridge.R-lo
  let m := 1-539*hi/1000
  let e := TournamentonBridge.sqrtUp hi
  let k : ℚ := 63/50
  decide (0 < m ∧ 0 ≤ e ∧ hi ≤ e^2 ∧ e*k*a+a*(u+(k*hi)^2)/(4*m) ≤ 3*m/4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem five_arm_mesh : (List.range 64).all fiveArmBin = true := by decide +kernel

/-- The stored quadratic reserve suffices when the real coefficient is below the actual scalar. -/
theorem unit_from_reserve (x m u a z p l : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (ha : 3/4 ≤ a) (hz : z ≤ a*p) (hl : 4*a*l = x*(z+u))
    (hm : a = m-x*u/3) : a-x*p+l ≤ m-3*x*p/4 := by
  have hxu := mul_nonneg hx hu
  have hcost : 4*a*l ≤ x*(a*p+u) := by
    rw [hl]
    exact mul_le_mul_of_nonneg_left (by linarith) hx
  by_contra! hf
  have hbad := mul_lt_mul_of_pos_left hf (show 0 < 4*a by linarith)
  nlinarith [mul_nonneg (show 0 ≤ 4*a/3-1 by linarith) hxu,
    congrArg (fun v : ℝ => 4*a*v) hm]

/-- The unchanged output of the second bare fork is between the two path-word bands. -/
theorem twice_bare_gap (x z u m : ℝ) (hx : 0 ≤ x) (hu : u ≤ 203/500)
    (hz : z+x ≤ 1/2) (hm : m = 1-539*x/1000) :
    z+x*u/3 ≤ m-x-z ∧ m-x-z ≤ m-z-x*u/3 := by
  have hxu := mul_le_mul_of_nonneg_left hu hx
  constructor <;> linarith

/-- A directly attached leafy three-edge branch lies above the bare-fork real coefficient. -/
theorem leafy_three_above_bare (x z b l : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/3)
    (hz : z+x ≤ 1/2) (hb : b = 1-x/2) (hl : l ≤ 3*(203/500)*x/8) :
    x+z ≤ b^2-l-b*z := by
  have hprod := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+b by linarith)
  have hsq := mul_le_mul_of_nonneg_left hx' hx
  rw [hb] at hprod ⊢
  nlinarith

/-- With the earlier bare-fork representative the leafy two-edge branch compares in both coordinates. -/
theorem leafy_two_above_bare (x z a l m : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/3)
    (hz : z+x ≤ 1/2) (ha : a = 1-3*x/4) (hl : l ≤ 352*x/1000)
    (hm : m = 1-539*x/1000) : z ≤ a-l-z ∧ x ≤ m := by
  constructor <;> linarith

/-- A truncated high representative also lies below the scalar of each ordinary input. -/
theorem capped_three_arm (x z m q : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/3)
    (hz : 0 ≤ z) (hz' : z ≤ 203/500) (hs : z+x ≤ 1/2)
    (hm : m = 1-539*x/1000) (hq : 1-675*x/1000 ≤ q) :
    m^2-m*z*q ≤ m-z := by
  have hm0 : 0 ≤ m := by linarith
  have hzsmall : 0 ≤ 539/1000-675*z/1000 := by linarith
  have budget : 0 ≤ 539/1000*(m-z)-675*m*z/1000 := by
    by_cases hh : x ≤ 1/10
    · nlinarith [mul_nonneg (show 0 ≤ m-946/1000 by linarith) hzsmall]
    · nlinarith [mul_nonneg (show 0 ≤ m-82/100 by linarith) hzsmall]
  have hprod := mul_le_mul_of_nonneg_left hq (mul_nonneg hm0 hz)
  have hfac : m-m^2-(1-m)*z = 539*x/1000*(m-z) := by rw [hm]; ring
  nlinarith [mul_nonneg hx budget]

end TournamentonOrderedFork

namespace TournamentonPairedPaths

abbrev Row := Fin 3 → ℚ

def cycle (i j : Fin 3) : ℚ :=
  if i = j then 0 else if (i.val+1)%3 = j.val then 1 else -1

def step (weight : Row) (kernel : Fin 3 → Fin 3 → ℚ) (f : Row) (i : Fin 3) : ℚ :=
  ∑ j, weight j * kernel i j * f j

def goodSign (i j : Fin 3) : ℚ :=
  let degree : Row := ![1/10, 1/10, -1/5]
  degree i - degree j + 21/100 * cycle i j

def envelope (s : ℚ) (i : Fin 3) : ℚ :=
  1+s*(step (fun _ => 1/3) goodSign (fun _ => 1) i)+(if i = 0 then 1/250 else 0)

/-- Exact ordered-kernel and contraction inequalities on a three-block host. -/
theorem good_host :
    (∀ i j, |goodSign i j| ≤ 1 ∧ goodSign i j = -goodSign j i) ∧
    (∀ i, envelope 1 i * envelope (-1) i ≤ 999/1000) ∧
    (∀ s ∈ ([1,-1] : List ℚ), ∀ i,
      step (fun _ => 1/3) (fun v w => 1+s*goodSign v w) (envelope s) i ≤
        3599/3600 * envelope s i) ∧
    step (fun _ => 1/3) goodSign (step (fun _ => 1/3) goodSign (fun _ => 1)) 0 = 1/1000 := by
  decide +kernel

def badWeight : Row := ![1/10, 9/20, 9/20]

def badPathTwo (s : ℚ) : Row :=
  let action := step badWeight (fun v w => 1+s*cycle v w)
  action (action (fun _ => 1))

/-- Five identical pairs of two-edge arms already violate this particular orientation rule. -/
theorem bad_paired_spider :
    badPathTwo 1 0 = 263/200 ∧ badPathTwo (-1) 0 = 263/200 ∧
    1 < ∑ i, badWeight i * (badPathTwo 1 i * badPathTwo (-1) i)^4 ∧
    1 < ∑ i, badWeight i * (badPathTwo 1 i * badPathTwo (-1) i)^5 := by
  decide +kernel

/-- Outward rational bounds for the universal 70-edge path test. -/
theorem finite_horizon_constants :
    3*(1/(49/50)+1/((49/50)*(49/50-637/1000))) < (12 : ℚ) ∧
    2*24^2 ≤ (34 : ℚ)^2 ∧ 4*(49/50 : ℚ)^69 < 1 := by
  norm_num

end TournamentonPairedPaths

namespace TournamentonCentralMessage

/-- Rational majorants for the square-root sum of the two squared cross-block norms. -/
theorem near_regular_constants :
    (1+203/500)*(203/500)+(1/10000)^2 < (757/1000 : ℚ)^2 ∧
    (539/1000 : ℚ)-(1+4*637/1000)/100-32/100000 ≥ 1/2 ∧
    (637/1000 : ℚ)+8/10000 < 64/100 ∧
    (1/2 : ℚ)*(1-(64/100)^2) > (49/100)^2 ∧
    2*((203/500 : ℚ)+(1/10000)^2+(203/500)*((1+203/500)*(203/500)+(1/10000)^2))
      < (1131/1000)^2 ∧
    ((1131/1000 : ℚ)+(3/2)*14/10000)^2 < 129/100 ∧
    (129/100 : ℚ)/(592/1000) < 2*(113/100)-(113/100)^2*(1/10000)^2 := by
  norm_num

/-- Summing the normalized root-message errors in the bounded-kernel theorem. -/
theorem balanced_uniform_budget (b : ℝ) (hb' : b ≤ 1/10000) :
    5*(1+b) ≤ 6*(1-14*b) ∧
    2+8+168+72+(1+288+72+72)*b ≤ 300 ∧
    300*b+1/9 ≤ 1/6 := by
  constructor
  · linarith
  constructor <;> linarith

end TournamentonCentralMessage

namespace TournamentonSampling

/-- Correcting an antisymmetric kernel by a difference of potentials prescribes
its row averages up to subtraction of their weighted mean. -/
theorem corrected_row {ι : Type*} [Fintype ι] (p d e : ι → ℝ) (c : ι → ι → ℝ)
    (hp : ∑ j, p j = 1) (he : ∀ i, e i = d i - ∑ j, p j * c i j)
    (hz : ∑ i, p i * (∑ j, p j * c i j) = 0) (i : ι) (s : ℝ) :
    ∑ j, p j * ((c i j + e i - e j) / s) = (d i - ∑ j, p j * d j) / s := by
  have hemean : ∑ j, p j * e j = ∑ j, p j * d j := by
    simp_rw [he, mul_sub]
    rw [Finset.sum_sub_distrib, hz, sub_zero]
  simp_rw [← mul_div_assoc, mul_sub, mul_add]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp, one_mul, hemean, he i]
  ring

/-- Skew symmetry forces the weighted mean of the row averages to vanish. -/
theorem skew_mean {ι : Type*} [Fintype ι] (p : ι → ℝ) (c : ι → ι → ℝ)
    (hc : ∀ i j, c i j = -c j i) : ∑ i, p i * (∑ j, p j * c i j) = 0 := by
  simp_rw [Finset.mul_sum]
  have h : (∑ i, ∑ j, p i * (p j * c i j)) = -(∑ i, ∑ j, p i * (p j * c i j)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hc j i]
    ring
  linarith

end TournamentonSampling

namespace TournamentonShortFork

/-- The directly leafy unit/two-edge fork dominates the leafy unit/C1 fork
in its real coefficient. The identity retains the variance and spectral terms. -/
theorem leafy_real_order (x u X : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 3)
    (hu : 0 ≤ u) (hX : 0 ≤ X) :
    let a := 1 - 3*x/4
    let b := 1 - x/2
    a - x*(a^2+u)/(4*a)-X ≤ b^2-x*u/4-b*X := by
  dsimp
  have ha : 0 < 1 - 3*x/4 := by linarith
  have hdiff : (1-x/2)^2-x*u/4-(1-x/2)*X -
      (1-3*x/4-x*((1-3*x/4)^2+u)/(4*(1-3*x/4))-X) =
      x^2/16 + x*u*(1/(1-3*x/4)-1)/4+x*X/2 := by
    have factor (a : ℝ) (h : a ≠ 0) : x*(a^2+u)/(4*a) = x*a/4 + (x*u/4)*(1/a) := by
      field_simp [h]
    rw [factor _ (ne_of_gt ha)]
    ring
  have hi : 0 ≤ 1/(1-3*x/4)-1 := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ ha).mpr
    linarith
  apply sub_nonneg.mp
  rw [hdiff]
  positivity

/-- Both low-representative comparisons needed for the three-arm receiver. -/
theorem short_receiver (m x X : ℝ) (hm : 1/2 ≤ m) (hm' : m ≤ 1)
    (hx : 0 ≤ x) (hX : 0 ≤ X) : m^2-2*m*X+X ≤ 1 ∧ x ≤ m*(2*x+X) := by
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2*m-1) hX,
      mul_nonneg (by linarith : 0 ≤ 1-m) (by linarith : 0 ≤ 1+m)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2*m-1) hx,
      mul_nonneg (by linarith : 0 ≤ m) hX]

end TournamentonShortFork

namespace TournamentonShortFork

def commonMiddleBin (i : Nat) : Bool :=
  let lo := (i : ℚ)/192
  let hi := (i+1 : ℚ)/192
  let u := (203/500 : ℚ)-lo
  let al := 1-3*hi/4
  let ah := 1-3*lo/4
  let ml := 1-539*hi/1000
  let e := TournamentonBridge.sqrtUp hi
  let g := TournamentonBridge.sqrtUp (hi*u)
  decide (0 ≤ e ∧ hi ≤ e^2 ∧ 0 ≤ g ∧ hi*u ≤ g^2 ∧ 0 < al ∧
    1/100 ≤ 211/1000*(1-e)+ml/3-ah/4-hi/16-u*(2/al-1)/4-g/2)

theorem common_middle_mesh : (List.range 64).all commonMiddleBin = true := by decide +kernel

end TournamentonShortFork

namespace TournamentonMomentBounds

/-- The tangent minorant for the extremal third score moment. -/
theorem cubic_contact (p t : ℝ) :
    let f := fun s : ℝ => s^3-(4*p-1)*s^2
    f t - (f p + (3*p^2-2*(4*p-1)*p)*(t-p)) = (t-(2*p-1))*(t-p)^2 := by
  dsimp
  ring

/-- The exact surplus over twice the squared degree variance. -/
theorem cubic_gap (p : ℝ) :
    let x := p-p^2+p^3/3
    x-p*(1-p)^3-2*x^2 = p^3*(1+3*(1-p)+6*(1-p)^2+2*(1-p)^3)/9 := by
  dsimp
  ring

/-- Contact with the outer linear segment for the fourth moment lower bound. -/
theorem quartic_contact (l b t : ℝ) :
    let a := l^2+2*l*b+3*b^2
    let f := fun s : ℝ => s^4-a*s^2
    f t - (f b + (4*b^3-2*a*b)*(t-b)) = (t-b)^2*(t-l)*(t+l+2*b) := by
  dsimp
  ring

open TournamentonPairedPaths

/-- The rational three-block regular host and the distance polynomial budget
for the rigid tree with 1024 distinct branches. -/
theorem rigid_balanced_certificate :
    (∀ i : Fin 3,
      let op := step (fun _ => 1/3) (fun j k => cycle j k/2)
      let h : Row := ![1,0,-1]
      op (op h) i = -h i/12) ∧
    (let z := (1/12 : ℚ)
     ((1024*z*(1-2*z/(1-z))-1)^2-1-(3*18433-1)*z)/(2*z) = 92039/121) := by
  decide +kernel

end TournamentonMomentBounds

namespace TournamentonRareBlock

abbrev Values := ℝ × ℝ

/-- Normalized transition from the rare winning block or the common block. -/
def outgoing (p : ℝ) (f : Values) : Values :=
  (p*f.1 + 2*(1-p)*f.2, (1-p)*f.2)

def incoming (p : ℝ) (f : Values) : Values :=
  (p*f.1, 2*p*f.1 + (1-p)*f.2)

def multiply (f g : Values) : Values := (f.1*g.1, f.2*g.2)

/-- At root 0 the incoming children are 1, 3, 4, and the outgoing child is 2. -/
def tenVertexDensity (p : ℝ) : ℝ :=
  let leaf : Values := (1, 1)
  let five := outgoing p leaf
  let one := multiply (incoming p five) (outgoing p leaf)
  let two := multiply (incoming p leaf) (outgoing p leaf)
  let children := multiply (incoming p one) (outgoing p two)
  let root := multiply children (multiply (incoming p leaf) (incoming p leaf))
  p*root.1 + (1-p)*root.2

theorem ten_vertex_polynomial (p : ℝ) :
    tenVertexDensity p = 1+p^2-4*p^3-8*p^4+20*p^5-8*p^6-2*p^7+p^8 := by
  dsimp [tenVertexDensity, outgoing, incoming, multiply]
  ring

theorem ten_vertex_excess :
    tenVertexDensity (1/32) - 1 = 931782593/1099511627776 := by
  rw [ten_vertex_polynomial]
  norm_num

end TournamentonRareBlock

namespace TournamentonCentralLeaf

/-- The two-step path and the complementary Cauchy test have product at most one. -/
theorem path_complement (d c : ℝ) : (1+d+c)*(1-d-c) ≤ 1 := by
  nlinarith [sq_nonneg (d+c)]

/-- Scalar part of the ordinary-square gluing bound with a direct central leaf. -/
theorem six_factor (d c : ℝ) (hs : 0 ≤ 1-d) (ht : 0 ≤ 1+d+c)
    (hu : 0 ≤ 1+d-c) (hv : 0 ≤ 1-d-c) :
    (1-d)^2*(1+d+c)^2*(1+d-c)*(1-d-c) ≤ 1 := by
  have hh : 0 ≤ 1-c := by linarith
  have hb : 1+c/2 ≥ 0 := by linarith
  have hp : (1-d)*(1+d+c) ≤ (1+c/2)^2 := by nlinarith [sq_nonneg (2*d+c)]
  have hq : (1+d-c)*(1-d-c) ≤ (1-c)^2 := by nlinarith [sq_nonneg d]
  have hc : c+3 ≥ 0 := by linarith
  have hcube : (1+c/2)^2*(1-c) ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg c) hc]
  have p2 := mul_self_le_mul_self (mul_nonneg hs ht) hp
  have q2 := mul_le_mul_of_nonneg_left hq (mul_self_nonneg ((1-d)*(1+d+c)))
  have both := mul_le_mul_of_nonneg_right p2 (sq_nonneg (1-c))
  have bound := mul_self_le_mul_self (mul_nonneg (sq_nonneg (1+c/2)) hh) hcube
  calc
    _ = ((1-d)*(1+d+c))*((1-d)*(1+d+c))*((1+d-c)*(1-d-c)) := by ring
    _ ≤ _ := q2
    _ ≤ _ := both
    _ = ((1+c/2)^2*(1-c))*((1+c/2)^2*(1-c)) := by ring
    _ ≤ 1 := by simpa using bound

end TournamentonCentralLeaf

namespace TournamentonMixedForkChain

/-- The scalar reserve pays the square cost at a degree-two point with a side leaf. -/
theorem signed_reserve (ap an dp dn : ℝ)
    (hp : 0 ≤ ap) (hn : 0 ≤ an) (hq : 0 ≤ dp) (hr : 0 ≤ dn) :
    -(ap-an) + 6/25*ap + 209/250*an + 19/10*(203/500)*dn +
      5/14*((1+(203/500)^2)*ap+(203/500)^2*an+
        (203/500)*(1+(203/500)^2)*dp+(203/500)^2*dn)
    ≤ 6/25*dp + 19/10*an + 209/250*dn := by
  linarith

/-- The square is charged on the positive and negative ranges separately. -/
theorem split_square (a l h : ℝ) (hl : -l ≤ a) (hh : a ≤ h) :
    a^2 ≤ h * max a 0 + l * max (-a) 0 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, max_eq_right (by linarith : -a ≤ 0)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hh)]
  · have hn : 0 ≤ -a := by linarith
    rw [max_eq_right (le_of_not_ge ha), max_eq_left hn]
    nlinarith [mul_nonneg hn (show 0 ≤ l+a by linarith)]

end TournamentonMixedForkChain

namespace TournamentonThreeArms

/-- The square of the product retains a definite loss when one factor lies below
the arithmetic mean. The two remaining factors can be arbitrary nonnegative reals. -/
theorem minority_deficit (a b c h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hm : a+b+c = 3*h) :
    (3/4 : ℝ)*h^4*(max (h-c) 0)^2 ≤ h^6-(a*b*c)^2 := by
  have hh : 0 ≤ h := by linarith
  have hsum : 3*h-c = a+b := by linarith
  have hp : a*b ≤ ((3*h-c)/2)^2 := by
    rw [hsum]
    nlinarith [sq_nonneg (a-b)]
  have hd : (4*h-c)/4*(h-c)^2 ≤ h^3-a*b*c := by
    calc
      _ = h^3-((3*h-c)/2)^2*c := by ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right hp hc) _
  have hkeep : (3/4 : ℝ)*h*(max (h-c) 0)^2 ≤ h^3-a*b*c := by
    apply le_trans _ hd
    by_cases hcv : c ≤ h
    · rw [max_eq_left (sub_nonneg.mpr hcv)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcv) (sq_nonneg (h-c))]
    · rw [max_eq_right (by linarith : h-c ≤ 0)]
      simpa using mul_nonneg (show 0 ≤ (4*h-c)/4 by linarith) (sq_nonneg (h-c))
  calc
    _ = ((3/4 : ℝ)*h*(max (h-c) 0)^2)*h^3 := by ring
    _ ≤ (h^3-a*b*c)*(h^3+a*b*c) := by
      apply mul_le_mul hkeep (le_add_of_nonneg_right (by positivity)) (by positivity)
      exact le_trans (by positivity) hkeep
    _ = _ := by ring

end TournamentonThreeArms

namespace TournamentonDiameterNine

/-- The bare three-arm coefficient uses the actual scale of the leafy short arm. -/
theorem bare_real_lower (x : ℝ) (hx : 0 ≤ x) :
    1-1795/1000*x ≤ (1-3*x/4)^2 := by
  nlinarith [sq_nonneg x]

/-- Four balanced factors at the leafy three-arm fork leave only a scalar message. -/
theorem leafy_scalar (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    (1-3*x/4)^2*(1+(578/1000)*x/4)^4 ≤ 1-(539/1000)*x := by
  let y : ℝ := (578/1000)*x/4
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hfour : (1-4*y)*(1+y)^4 ≤ 1 := by
    nlinarith [sq_nonneg y, pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 5]
  have hb : (1-3*x/4)^2 ≤ (1-(539/1000)*x)*(1-4*y) := by
    dsimp [y]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
  change (1-3*x/4)^2*(1+y)^4 ≤ _
  calc
    _ ≤ ((1-(539/1000)*x)*(1-4*y))*(1+y)^4 :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (1-(539/1000)*x)*((1-4*y)*(1+y)^4) := by ring
    _ ≤ (1-(539/1000)*x)*1 := mul_le_mul_of_nonneg_left hfour (by linarith)
    _ = _ := by ring

end TournamentonDiameterNine

namespace TournamentonDiameterNine

private def radiusBin (l h p s : ℚ) : Bool :=
  let c : ℚ := 539/1000
  let r : ℚ := 203/500
  let m := 1-c*h
  let M := 1-c*l
  let nl := 2*p-(3/2)*h*(1-p)
  let nh := 2*s-(3/2)*l*(1-s)
  let a := nl / (if nl < 0 then m else M)
  let A := nh / (if nh < 0 then M else m)
  let q := (max ((2-3*h/2)*nh) ((2-3*l/2)*nh)+3*h)/m^2
  let v := 1+4*min (min r (1/2-l)*q) (4*(r-l)/m^2)
  let rad := 1+4*h*(q+(r-l)/m^2)
  let e := TournamentonBridge.sqrtUp rad
  let z := e+2*h*max |a| |A|
  let k := 4*(c+c^2*l/2+c^3*l^2/3)+2*a
  let phi := (List.range 6).foldl (fun acc i => acc+z^i/(i+2).factorial) 0 +
    z^6 / (40320*(1-z/9))
  let budget := (List.range 7).foldl (fun acc i => acc+k^(i+1)*l^i/(i+1).factorial) 0
  decide (0 ≤ rad ∧ 0 ≤ e ∧ rad ≤ e^2 ∧ 0 ≤ z ∧ z < 9 ∧ 0 < k ∧
    budget-v*phi ≥ 1/100)

private def radiusMesh : Nat → Bool → ℚ → ℚ → ℚ → ℚ → Bool
  | 0, _, l,h,p,s => radiusBin l h p s
  | d+1, splitX,l,h,p,s => radiusBin l h p s ||
    (if splitX then
      radiusMesh d false l ((l+h)/2) p s && radiusMesh d false ((l+h)/2) h p s
    else radiusMesh d true l h p ((p+s)/2) && radiusMesh d true l h ((p+s)/2) s)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 65536 in
/-- Exact rational test for all terminal boxes of the radius-four endpoint estimate. -/
theorem weighted_endpoint_mesh : radiusMesh 14 true 0 (1/3) 0 1 = true := by
  decide +kernel

end TournamentonDiameterNine

namespace TournamentonTripleProjection

/-- The projection of a row onto the score direction controls the error
on its orthogonal complement, including either sign of the minority input. -/
theorem correlated_row {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r u z : E) (a M : ℝ) (hr : ‖r‖ ≤ 1) (hu : ‖u‖ = 1)
    (hz : inner ℝ u z = 0) (hM : ‖z‖ ^ 2 ≤ M) :
    |inner ℝ r (a • u + z) - a * inner ℝ r u| ≤
      Real.sqrt (1 - (inner ℝ r u) ^ 2) * Real.sqrt M := by
  let b := inner ℝ r u
  have hs : ‖r - b • u‖ ^ 2 = ‖r‖ ^ 2 - b ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    dsimp [b]
    ring
  have hbound : ‖r - b • u‖ ≤ Real.sqrt (1 - b ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [hs]
    nlinarith [norm_nonneg r]
  have heq : inner ℝ r (a • u + z) - a * inner ℝ r u = inner ℝ (r - b • u) z := by
    rw [inner_add_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left, hz]
    ring
  rw [heq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hbound (Real.le_sqrt_of_sq_le hM) (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Exact remainder after averaging the two children of the majority sign. -/
theorem three_input_difference (y c h : ℝ) :
    (1-y+c)*(1+y+(h-c)/2)^2-(1+y+h) =
    -(1+y+h)*(y-c)^2+(1-y+c)*(h+c)^2/4 := by ring

end TournamentonTripleProjection

namespace TournamentonDecoratedHalfChain

/-- The loss per interior edge stays above the threshold used in the geometric estimate. -/
theorem edge_factor_floor (x : ℝ) (hx : x ≤ 1/3) :
    4999/5000 ≤ Real.exp (-((1-(97/98:ℝ)^2)/64)*x) := by
  have h := Real.add_one_le_exp (-((1-(97/98:ℝ)^2)/64)*x)
  linarith

/-- Uniform propagation of the component perpendicular to a changing half-edge direction. -/
theorem geometric_remainder (b e L : ℝ) (hb : 4999/5000 ≤ b) (he : 0 ≤ e)
    (r : ℕ → ℝ) (h0 : r 0 ≤ 600*e + 4*L)
    (hs : ∀ k, r (k+1) ≤ (97/98)*r k + 6*e*b^k) (k : ℕ) :
    r k ≤ 600*e*b^k + 4*(97/98)^k*L := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hb0 : 0 ≤ b := by linarith
    have hcoef : (97/98:ℝ)*600+6 ≤ 600*b := by linarith
    have h := mul_le_mul_of_nonneg_right hcoef (mul_nonneg he (pow_nonneg hb0 k))
    calc
      _ ≤ (97/98)*r k + 6*e*b^k := hs k
      _ ≤ (97/98)*(600*e*b^k + 4*(97/98)^k*L) + 6*e*b^k := by gcongr
      _ ≤ _ := by rw [pow_succ b, pow_succ (97/98:ℝ)]; linarith

/-- The scalar and perpendicular parts use the two deficits simultaneously. -/
theorem half_square (H J a r : ℝ) (hH : 0 ≤ H) (hH' : H ≤ 1)
    (hJ : 0 ≤ J) (hJ' : J ≤ 1) (ha : a^2 ≤ H*J)
    (hr : r^2 ≤ (1-H)/2 + (1-J)/2) : a^2+r^2 ≤ 1 := by
  nlinarith [mul_nonneg hH (sub_nonneg.mpr hJ'), mul_nonneg hJ (sub_nonneg.mpr hH')]

end TournamentonDecoratedHalfChain

namespace TournamentonCenteredFork
open MeasureTheory

/-- Opposite offsets cancel at the shared root even if either shifted envelope changes sign. -/
lemma centered_pair_pointwise (s t u v a : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsu : s ≤ u) (htv : t ≤ v) : (s*t)^2 ≤ ((u-a)^4+(v+a)^4)/2 := by
  have prod := mul_le_mul hsu htv ht (hs.trans hsu)
  have hmean : s*t ≤ ((u+v)/2)^2 := by nlinarith [sq_nonneg (u-v)]
  have hquad : ((u+v)/2)^2 ≤ ((u-a)^2+(v+a)^2)/2 := by
    nlinarith [sq_nonneg (u-v-2*a)]
  calc
    (s*t)^2 ≤ (((u-a)^2+(v+a)^2)/2)^2 :=
      pow_le_pow_left₀ (mul_nonneg hs ht) (hmean.trans hquad) 2
    _ ≤ ((u-a)^4+(v+a)^4)/2 := by nlinarith [sq_nonneg ((u-a)^2-(v+a)^2)]

/-- Integrating the two shifted fourth moments gives the ordinary square endpoint. -/
theorem centered_pair_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s t u v a : α → ℝ)
    (hpt : ∀ᵐ z ∂μ, 0 ≤ s z ∧ 0 ≤ t z ∧ s z ≤ u z ∧ t z ≤ v z)
    (hist : Integrable (fun z => (s z*t z)^2) μ)
    (hiu : Integrable (fun z => (u z-a z)^4) μ)
    (hiv : Integrable (fun z => (v z+a z)^4) μ)
    (hu : (∫ z, (u z-a z)^4 ∂μ) ≤ 1) (hv : (∫ z, (v z+a z)^4 ∂μ) ≤ 1) :
    (∫ z, (s z*t z)^2 ∂μ) ≤ 1 := by
  have major : (∫ z, (s z*t z)^2 ∂μ) ≤ (∫ z, ((u z-a z)^4+(v z+a z)^4)/2 ∂μ) := by
    apply integral_mono_ae hist ((hiu.add hiv).div_const 2)
    filter_upwards [hpt] with z hz
    exact centered_pair_pointwise _ _ _ _ _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  rw [integral_div, integral_add hiu hiv] at major
  linarith

end TournamentonCenteredFork

namespace TournamentonSkewThirdMoment

/-- Numeric step after the two Jensen bounds for the antiperiodic Sobolev constant. -/
theorem third_norm_constant (a I : ℝ) (ha : 0 ≤ a) (hc : a^3=2/5) (hI : 69/50 ≤ I) :
    a^2*(5/3) < (48/100)*I^2 := by
  have hroot : a < 737/1000 := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 737/1000) h 3
    linarith
  have hs := mul_self_le_mul_self ha hroot.le
  have hi := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 69/50) hI
  nlinarith

end TournamentonSkewThirdMoment

namespace TournamentonPackingSpider

/-- Four two-edge arms use each sign combination once. -/
theorem four_arm_bound (d q : ℝ) (h : d^2 + q^2 ≤ 1) :
    (1-(d+q)^2)*(1-(d-q)^2) ≤ (1-q^2)^2 := by
  nlinarith [sq_nonneg (d*q), mul_nonneg (sq_nonneg d) (sub_nonneg.mpr h), sq_nonneg d]

private theorem ten_arm_taylor (q : ℝ) (hq : |q| ≤ 1/20) :
    (1+q)^10 ≤ 1+10*q+60*q^2 := by
  have hp (j : ℕ) : q^j ≤ (1/20 : ℝ)^j := by
    calc q^j ≤ |q^j| := le_abs_self _
         _ = |q|^j := abs_pow _ _
         _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hq _
  have hc : 45+120*q+210*q^2+252*q^3+210*q^4+120*q^5+45*q^6+10*q^7+q^8 ≤ 60 := by
    have h1 := hp 1
    norm_num at h1
    linarith [hp 2,hp 3,hp 4,hp 5,hp 6,hp 7,hp 8]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg q)]

/-- Repeated absorption of a nonnegative multiplicative cost. -/
private theorem absorption (p a : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) (h : p*(1+a) ≤ 1)
    (n : ℕ) : p^n*(1+(n:ℝ)*a) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := by positivity
    have haux : 1+((n:ℝ)+1)*a ≤ (1+(n:ℝ)*a)*(1+a) := by nlinarith [mul_nonneg hn (sq_nonneg a)]
    calc p^(n+1)*(1+((n+1:ℕ):ℝ)*a) ≤ p^(n+1)*((1+(n:ℝ)*a)*(1+a)) := by
           push_cast
           exact mul_le_mul_of_nonneg_left haux (pow_nonneg hp _)
         _ = (p^n*(1+(n:ℝ)*a))*(p*(1+a)) := by ring
         _ ≤ 1*1 := mul_le_mul ih h (by positivity) zero_le_one
         _ = 1 := by norm_num

/-- Sixty or more balanced four-arm groups absorb the quadratic error of ten biased arms. -/
theorem small_variance (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ (1-q^2)^2)
    (hq : |q| ≤ 1/20) (k : ℕ) (hk : 60 ≤ k) : p^k*(1+q)^10 ≤ 1+10*q := by
  have hlow := (abs_le.mp hq).1
  have hhi := (abs_le.mp hq).2
  have hq2 : q^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlow)]
  have hbase : p*(1+2*q^2) ≤ 1 := by
    calc p*(1+2*q^2) ≤ (1-q^2)^2*(1+2*q^2) := mul_le_mul_of_nonneg_right hpq (by positivity)
         _ ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (q^2)) (sub_nonneg.mpr hq2), sq_nonneg (q^2)]
  have habs := absorption p (2*q^2) hp (by positivity) hbase k
  have h60 : (60:ℝ) ≤ k := by exact_mod_cast hk
  have hlin : (1/2:ℝ) ≤ 1+10*q := by linarith
  have hrate : (60:ℝ) ≤ (1+10*q)*(2*(k:ℝ)) := by nlinarith [mul_nonneg (sub_nonneg.mpr hlin) (show 0 ≤ (k:ℝ) by positivity)]
  calc p^k*(1+q)^10 ≤ p^k*((1+10*q)*(1+(k:ℝ)*(2*q^2))) := by
         apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
         exact (ten_arm_taylor q hq).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hrate) (sq_nonneg q)])
       _ = (p^k*(1+(k:ℝ)*(2*q^2)))*(1+10*q) := by ring
       _ ≤ 1*(1+10*q) := mul_le_mul_of_nonneg_right habs (by linarith)
       _ = _ := one_mul _

end TournamentonPackingSpider

namespace TournamentonThreeArmPruning

/-- Row identity before division by the majority leaf factor, valid also at its zero. -/
theorem row_factor (y s e h v : ℝ) (hs : s^2 = (1-y)*(1+y)) :
    (1-y+e*s*v)*(1+y+e*s*(h-v)/2)^2 =
    (1+y)*(1-(y-e*s*v)^2+e*s*(1-y)*h+e^2*s^2*h*v+
      e^2*(1-y)*(1-y+e*s*v)*(h-v)^2/4) := by
  linear_combination (e^2*(1-y+e*s*v)*(h-v)^2/4)*hs

/-- Sharp squared bound for the factor in the linear row error. -/
theorem row_slope (y s : ℝ) (hs : s^2 = (1-y)*(1+y)) : s*(1-y) ≤ 13/10 := by
  have h : (s*(1-y))^2 ≤ 27/16 := by
    nlinarith [mul_nonneg (sq_nonneg (y+1/2)) (show 0 ≤ (y-3/2)^2+1/2 by positivity),
      congrArg (fun t : ℝ => t*(1-y)^2) hs]
  nlinarith [sq_nonneg (s*(1-y)-13/10)]

/-- Closed rational intervals for domination by a single leaf with factor 1-13x/20. -/
def bin (i : ℕ) : Bool :=
  let lo : ℚ := i/384
  let hi : ℚ := (i+1)/384
  let b := 1-3*hi/4
  let u := TournamentonBridge.R-lo
  let e := TournamentonBridge.sqrtUp hi
  let v := TournamentonBridge.sqrtUp u
  let cost := 39/40*e*(1-3*lo/4)+3*hi*v/4+(1+e*v/(2*b))*(u+9*hi^2/16)
  decide (0 ≤ e ∧ hi ≤ e^2 ∧ 0 ≤ v ∧ u ≤ v^2 ∧ 0 < b ∧
     cost+1/100 ≤ 3/2-13/20-9*hi/16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pruning_mesh : (List.range 128).all bin = true := by decide +kernel

end TournamentonThreeArmPruning
