import ResidualEliminate
import WideResidual
import Mathlib.Tactic.Push

/-! Boundary cases for the elementary comparison. The trace split
need not be nonnegative in both parts. No subdivision is used. -/
noncomputable section
namespace Qutrit.Residual

theorem large_caps {g : ℝ} (hg : 1 ≤ g) (hg2 : g^2 ≤ 2) :
    alpha g+(g^2-1)^2/3 ≤ 3/4*gamma g ∧ 2*beta g ≤ 3*gamma g := by
  have hg0 : 0 < g := by linarith
  have hi : 1 ≤ g^2 := by nlinarith
  have hm : (g^2-1)^2 ≤ 1 := by nlinarith
  constructor
  · unfold alpha gamma
    have h3 := mul_le_mul_of_nonneg_left hg (sq_nonneg g)
    linarith only [h3,hi,hm,sq_nonneg (g^2)]
  · have he : 1+g^2 ≤ 3*g := by linarith
    unfold beta gamma
    linear_combination 2*mul_le_mul_of_nonneg_right he
      (show 0 ≤ g*(1+4*g+g^2) by positivity)

theorem large_vertex {g b c : ℝ} (hg : 1 ≤ g) (hg2 : g^2 ≤ 2)
    (hb : 0 ≤ b) (hs : slope g b c < 0) :
    cost g b c+(g^2-1)^2*c^2/3 ≤ gamma g*(b+c)^2 := by
  have hg0 : 0 < g := by linarith
  have hi : 1 ≤ g^2 := by nlinarith
  have hγ : 0 ≤ gamma g := by unfold gamma; positivity
  unfold slope at hs
  have hc : 0 ≤ c := by
    by_contra! hn
    have ht := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi) hn.le
    linarith only [ht,hs,mul_nonneg (sq_nonneg g) hb]
  have hbc : 4*b ≤ c := by
    linarith only [hs,mul_le_mul_of_nonneg_right hi hb,mul_le_mul_of_nonneg_right hg2 hc]
  obtain ⟨ha,hq⟩ := large_caps hg hg2
  unfold cost quadratic
  linear_combination mul_le_mul_of_nonneg_right ha (sq_nonneg c) +
    mul_le_mul_of_nonneg_right hq (mul_nonneg hb hc) +
    (1/4)*mul_le_mul_of_nonneg_right hbc (mul_nonneg hγ hc)

namespace Blocks
variable {g b c s u h j D K : ℝ} (a : Blocks g b c s u h j D K)
include a

theorem small_negative (hg : 0 < g) (hg' : g ≤ 1/4) (hc : c ≤ 0) :
    2*g^2*K ≤ alpha g*(b+c)^2 := by
  have hb := a.arm
  have hu := a.lower
  have hh := a.norm
  have h1 : τ g c s u ≤ 2*g*u := by
    unfold τ
    linarith only [hc,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) (a.corner.trans hc)]
  have h2 : τ g c s u ≤ b/4 := by
    linarith only [h1,mul_le_mul_of_nonneg_left a.upper hg.le,
      mul_le_mul_of_nonneg_right hg' hb]
  have h3 : h ≤ u := le_of_mul_le_mul_left (a.cross.trans h1) (by positivity)
  have h4 : j ≤ b^2/2 := by
    have ht : τ g c s u+2*g*h ≤ b/2 := by linarith only [h2,a.cross]
    linarith only [a.mixed,mul_le_mul_of_nonneg_left ht hb]
  have h5 := pow_le_pow_left₀ ((show 0 ≤ 2*g*h by positivity).trans a.cross) h2 2
  have h6 : D ≤ 21/16*b^2 := by
    have hσ := WideResidual.loss_square (s:=s) (u:=u) (show g^2 ≤ 2 by nlinarith)
    have hu2 := pow_le_pow_left₀ (show 0 ≤ 2*u by positivity) a.upper 2
    linarith only [a.tail,hσ,h5,hu2]
  have h7 : 3*b ≤ 4*(b+c) := by
    linarith only [(a.interval hg).2.1,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) hc,
      mul_le_mul_of_nonneg_right hg' hb]
  have h8 : K ≤ 6*(b+c)^2 := by
    have hb2 := pow_le_pow_left₀ (show 0 ≤ 3*b by positivity) h7 2
    linarith only [h4,h6,hb2,a.total,pow_le_pow_left₀ hh h3 2,sq_nonneg (b+c)]
  have h9 : 12*g^2 ≤ alpha g := by
    unfold alpha
    nlinarith [sq_nonneg (g^2)]
  linarith only [mul_le_mul_of_nonneg_left h8 (sq_nonneg g),
    mul_le_mul_of_nonneg_right h9 (sq_nonneg (b+c))]

theorem bound {k : ℝ} (hg : 0 < g) (hg2 : g^2 ≤ 2)
    (hk : Safe (alpha g) (beta g) (gamma g) (2*g^2*k)) :
    K ≤ k*(b+c)^2 := by
  have hb := a.arm
  apply le_of_mul_le_mul_left _ (show 0 < 2*g^2 by positivity)
  rw [← mul_assoc]
  by_cases hcase : 0 ≤ c ∨ 1/4 ≤ g
  · rcases le_or_gt 0 (slope g b c) with hs|hs
    · exact (a.reduce hg).trans ((a.raise_s hg hs).trans ((a.raise_u hg hcase).trans
        (extended hk (beta_ge hg.le) hb (a.interval hg).2.2)))
    have hi : 1 ≤ g := le_of_not_gt fun h => hs.not_ge (a.slope_small hg h.le hcase)
    have h₁ := a.paid_s hg
    have h₂ := a.raise_u hg hcase
    have h₃ := large_vertex hi hg2 hb hs
    exact (a.reduce hg).trans <| h₁.trans <| (add_le_add h₂ le_rfl).trans <|
      h₃.trans (mul_le_mul_of_nonneg_right hk.2.1 (sq_nonneg (b+c)))
  · push Not at hcase
    exact (a.small_negative hg hcase.2.le hcase.1.le).trans
      (mul_le_mul_of_nonneg_right hk.1 (sq_nonneg (b+c)))

end Blocks
#print axioms large_caps
#print axioms large_vertex
#print axioms Blocks.small_negative
#print axioms Blocks.bound
end Qutrit.Residual
