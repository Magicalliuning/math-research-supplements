import ConeQuadratic

/-! Algebraic elimination of the arm and corner scalars. The input
inequalities are those of the elementary estimate in Section 5 of
a22886. We keep a quadratic in two trace variables and clear all
denominators by multiplying by 2g². -/
noncomputable section
namespace Qutrit.Residual

def τ (g c s u : ℝ) := c+g^2*s+2*g*u

structure Blocks (g b c s u h j D K : ℝ) : Prop where
  arm : 0 ≤ b
  corner : s ≤ c
  lower : 0 ≤ u
  upper : 2*u ≤ b
  norm : 0 ≤ h
  cross : 2*g*h ≤ τ g c s u
  mixed : j ≤ b*(τ g c s u+2*g*h)
  tail : D ≤ τ g c s u ^ 2 - 2*g*u*(1+g^2)*s - g^2*(2+g^2)*s^2
  total : K ≤ b^2+2*(h^2-u^2)+2*j+D

def alpha (g : ℝ) := 1+4*g^2+g^4
def beta (g : ℝ) := g*(1+g^2)*(1+4*g+g^2)
def gamma (g : ℝ) := 2*g^2*(1+4*g+g^2)
def cost (g b c : ℝ) := quadratic (alpha g) (beta g) (gamma g) b c

def value (g b c s u : ℝ) :=
  2*g^2*(b^2-2*u^2+4*b*τ g c s u-2*g*u*(1+g^2)*s-g^2*(2+g^2)*s^2) +
    (1+2*g^2)*τ g c s u ^ 2

def slope (g b c : ℝ) := 4*g^2*b+(1-g^2)*c

theorem value_top (g b c : ℝ) : value g b c c (b/2) = cost g b c := by
  unfold cost quadratic value alpha beta gamma τ
  ring

theorem upper_id (g b c u : ℝ) :
    value g b c c (b/2) - value g b c c u =
    2*g*(b-2*u)*((1+g^2)^2*c+4*g^2*b+g^3*(b+2*u)) := by
  unfold value τ
  ring

theorem corner_id (g b c s u : ℝ) :
    value g b c c u - value g b c s u =
    2*g^2*(c-s)*(slope g b c+2*g^3*u)+3*g^4*(c-s)^2 := by
  unfold value τ slope
  ring

theorem beta_ge {g : ℝ} (hg : 0 ≤ g) : gamma g ≤ beta g := by
  unfold beta gamma
  linear_combination mul_nonneg (mul_nonneg hg (sq_nonneg (g-1)))
    (show 0 ≤ 1+4*g+g^2 by positivity)

namespace Blocks
variable {g b c s u h j D K : ℝ} (a : Blocks g b c s u h j D K)
include a

theorem reduce (hg : 0 < g) : 2*g^2*K ≤ value g b c s u := by
  have hj : j ≤ 2*b*τ g c s u := by
    linarith only [a.mixed,mul_le_mul_of_nonneg_left a.cross a.arm]
  have hh := pow_le_pow_left₀ (mul_nonneg (by positivity) a.norm) a.cross 2
  unfold value
  linear_combination mul_le_mul_of_nonneg_left a.total (show 0 ≤ 2*g^2 by positivity) +
    mul_le_mul_of_nonneg_left hj (show 0 ≤ 4*g^2 by positivity) +
    mul_le_mul_of_nonneg_left a.tail (show 0 ≤ 2*g^2 by positivity) + hh

theorem interval (hg : 0 < g) :
    0 ≤ (1+g^2)*c+2*g*u ∧ 0 ≤ (1+g^2)*c+g*b ∧ 0 ≤ b+2*c := by
  have ht := a.cross
  unfold τ at ht
  have h₁ : 0 ≤ (1+g^2)*c+2*g*u := by
    linarith only [ht,mul_nonneg hg.le a.norm,mul_le_mul_of_nonneg_left a.corner (sq_nonneg g)]
  have h₂ : 0 ≤ (1+g^2)*c+g*b := by
    linarith only [h₁,mul_le_mul_of_nonneg_left a.upper hg.le]
  have h₃ : 0 ≤ (1+g^2)*(b+2*c) := by
    linarith only [h₂,mul_nonneg (sq_nonneg (g-1)) a.arm]
  exact ⟨h₁,h₂,nonneg_of_mul_nonneg_right h₃ (by positivity)⟩

theorem raise_u (hg : 0 < g) (hcase : 0 ≤ c ∨ 1/4 ≤ g) :
    value g b c c u ≤ cost g b c := by
  rw [← value_top,← sub_nonneg,upper_id]
  refine mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr a.upper)) ?_
  rcases hcase with hc|hlo
  · have hb := a.arm
    have hu := a.lower
    positivity
  have h₁ := mul_nonneg (show 0 ≤ 1+g^2 by positivity) (a.interval hg).1
  have h₂ := mul_nonneg (mul_nonneg hg.le a.arm) (show 0 ≤ 4*g-1 by linarith only [hlo])
  have h₃ := mul_nonneg (pow_nonneg hg.le 3) a.arm
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left a.upper hg.le]

theorem raise_s (hg : 0 < g) (hs : 0 ≤ slope g b c) :
    value g b c s u ≤ value g b c c u := by
  rw [← sub_nonneg,corner_id]
  have hu := a.lower
  have he := sub_nonneg.mpr a.corner
  positivity

theorem paid_s (hg : 0 < g) :
    value g b c s u ≤ value g b c c u + (g^2-1)^2*c^2/3 := by
  have he := sub_nonneg.mpr a.corner
  have hn := mul_nonneg (mul_nonneg (sq_nonneg g) he)
    (add_nonneg (mul_nonneg (by positivity : 0 ≤ 4*g^2) a.arm)
      (mul_nonneg (by positivity : 0 ≤ 2*g^3) a.lower))
  have h₁ := corner_id g b c s u
  unfold slope at h₁
  linarith only [h₁,hn,sq_nonneg (3*g^2*(c-s)+(1-g^2)*c)]

theorem slope_small (hg : 0 < g) (hg' : g ≤ 1) (hcase : 0 ≤ c ∨ 1/4 ≤ g) :
    0 ≤ slope g b c := by
  have hb := a.arm
  have hv : 0 ≤ 1-g^2 := by nlinarith
  unfold slope
  rcases hcase with hc|hlo
  · exact add_nonneg (by positivity) (mul_nonneg hv hc)
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 1+g^2)
  have h₁ := mul_nonneg hv (a.interval hg).2.1
  have h₂ := mul_nonneg (mul_nonneg hg.le hb) (show 0 ≤ 4*g-1 by linarith only [hlo])
  have h₃ : 0 ≤ (4*g^4+g^3)*b := by positivity
  linarith only [h₁,h₂,h₃]

end Blocks
#print axioms value_top
#print axioms Blocks.reduce
#print axioms Blocks.interval
#print axioms Blocks.raise_u
#print axioms Blocks.raise_s
#print axioms Blocks.paid_s
#print axioms Blocks.slope_small
end Qutrit.Residual
