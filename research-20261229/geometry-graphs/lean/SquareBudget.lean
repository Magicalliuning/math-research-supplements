import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! All constants for the two planar interval compensators are rational.
Here M bounds the support, A bounds the first absolute coordinate moment
and B bounds the absolute mixed moment. -/
noncomputable section
namespace SquareBudget

def upper (w : ℝ) : ℝ := w/(1-w)+3*w*(1-2*w)
def lower (w : ℝ) : ℝ := 1+3*w*max (2*w-1) 0
def cost (M A B k c tilt : ℝ) : ℝ :=
  let w := M/k
  let D₁ := min 2 (1+A/(k-M))*upper w
  let D₂ := upper w + max (3*w-1) 0/2 * (upper w+lower w)
  k * (1+c*(D₁+D₂)+tilt*9*B/k^2)
def Fits (M A B budget : ℝ) : Prop :=
  cost M A B 2 6 (4/3) ≤ budget ∧
  cost M A B 3 4 3 ≤ budget ∧
  cost M A B 4 5 (16/5) ≤ budget

theorem support_budget : Fits (11/10) (11/10) ((11/10)^2) 56 := by
  norm_num [Fits,cost,upper,lower,min_def,max_def]

def slope (M : ℝ) := M*(M+1)/4
def side (M : ℝ) := M*(1+slope M)/2
def product (M : ℝ) := M*(M+1)*(1+M^2)/8

theorem shell_budget : Fits (24/23) (side (24/23)) (product (24/23)) 48 := by
  norm_num [Fits,cost,upper,lower,side,slope,product,min_def,max_def]

theorem support_from_shell {δ ρ : ℝ} (hρ : ρ ≤ 1/48) (hp : 0 ≤ δ)
    (harea : δ ≤ 4*ρ) (hcenter : δ ≤ (4*ρ-δ)*(1+4*ρ)) :
    1+δ ≤ 24/23 := by
  have h : (4*ρ-δ)*(1+4*ρ) ≤ (4*(1/48:ℝ)-δ)*(1+4*(1/48:ℝ)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

lemma gap {u : ℝ} (hu : 0 ≤ u) : 1-9*u^2+12*u^3 ≥ 1/4 := by
  nlinarith only [mul_nonneg (show 0 ≤ 3*(4*u+1) by linarith) (sq_nonneg (u-1/2))]

theorem upper_mono {p w : ℝ} (_hp : 0 ≤ p) (hw : p ≤ w) (h : w < 1) :
    upper p ≤ upper w := by
  have hp' : 0 < 1-p := by linarith
  have hw' : 0 < 1-w := by linarith
  have den : 0 ≤ 1+(3-6*(p+w))*(1-p)*(1-w) := by
    rcases le_total 0 (3-6*(p+w)) with hs|hs
    · positivity
    have h₁ : (1-p)*(1-w) ≤ (1-(p+w)/2)^2 := by nlinarith [sq_nonneg (p-w)]
    have h₂ := mul_le_mul_of_nonpos_left h₁ hs
    linarith only [h₂,gap (u := 1-(p+w)/2) (by linarith)]
  unfold upper
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hw) den]

lemma upper_zero {w : ℝ} (hw : 0 ≤ w) (h : w < 1) : 0 ≤ upper w := by
  simpa [upper] using upper_mono (p := 0) le_rfl hw h

#print axioms support_budget
#print axioms shell_budget
#print axioms support_from_shell
#print axioms upper_mono
end SquareBudget
