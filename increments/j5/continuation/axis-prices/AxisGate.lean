import ResidualWindows
import AmplifiedWedge
import FixedPrice

/-! Joint exclusions from the centered price estimate and an upper
bound for the residual norm. This file is scalar. A matrix application
must obtain the norm bound from the same witness. -/
noncomputable section
namespace Qutrit.Residual
open Qutrit.CommonList Qutrit.Ranges

theorem axis_formula {g : ℝ} (hg : 0 ≤ g) (hl : g ≤ 1/2) :
    optimum g = alpha g/(2*g^2) := by
  have h : beta g ≤ alpha g := by
    unfold alpha beta
    linarith only [hl,pow_le_pow_left₀ hg hl 3,pow_le_pow_left₀ hg hl 4,
      pow_le_pow_left₀ hg hl 5]
  exact if_pos h

theorem price_restriction {w : Spec} (ht : total w = 1) (hP : squareSum w ≤ 1)
    (hn : ¬ Valid (prefixFee w)) {k : ℝ}
    (hk : squareSum w-w 8^2 ≤ k*(1-w 8)^2) :
    w 8 < 1 ∧ w 8 + (1-w 8)/8 < k*(1-w 8) ∧
    (k ≤ 11 → (97/96)*w 8 + (1-w 8)/8 < k*(1-w 8)) := by
  have he : w 8 + (1-w 8)^2/8 < squareSum w :=
    lt_of_not_ge fun h => hn (wedge_valid ht h)
  have hM : w 8 < 1 := by linarith only [he,hP,sq_nonneg (1-w 8)]
  have hu := sub_pos.mpr hM
  have hh : w 8 + (1-w 8)/8 < k*(1-w 8) := by
    apply lt_of_mul_lt_mul_right _ hu.le
    linarith only [he,hk]
  refine ⟨hM,hh,?_⟩
  intro hk'
  have hs : w 8 ≤ 729/730 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hk' hu.le]
  have hq : w 8 + (1-w 8)^2/8 + 1/96*w 8*(1-w 8) < squareSum w :=
    lt_of_not_ge fun h => hn (uniform_gain ht hs h)
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [hq,hk]

def AxisBounds (M g : ℝ) : Prop :=
  (0.516 ≤ g → g ≤ 0.618 → M < 9348/11773) ∧
  (0.462 ≤ g → g ≤ 0.723 → M < 2076/2561) ∧
  (0.42 ≤ g → g ≤ 0.815 → M < 11532/13957) ∧
  (0.274 ≤ g → M < 4116/4601) ∧
  (1/4 ≤ g → M < 951/1048)

theorem axis_bounds {w : Spec} (ht : total w = 1) (hp : squareSum w ≤ 1)
    (hn : ¬ Valid (prefixFee w)) {g : ℝ} (hg2 : g^2 ≤ 2)
    (h : 0 < g → squareSum w-w 8^2 ≤ optimum g*(1-w 8)^2) :
    AxisBounds (w 8) g := by
  have hb {k : ℝ} (hg : 0 < g) (hc : ModelBound g k) (hk : k ≤ 11) :
      97/96*w 8+(1-w 8)/8 < k*(1-w 8) := by
    have hd := (optimal_iff hg hg2 k).mp hc
    have he := (h hg).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    exact (price_restriction ht hp hn he).2.2 hk
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h₁ h₂
    linarith only [hb (by linarith) (band402 h₁ h₂) (by norm_num)]
  · intro h₁ h₂
    linarith only [hb (by linarith) (band445 h₁ h₂) (by norm_num)]
  · intro h₁ h₂
    linarith only [hb (by linarith) (band493 h₁ h₂) (by norm_num)]
  · intro h₁
    linarith only [hb (by linarith) (band870 h₁ hg2) (by norm_num)]
  · intro h₁
    linarith only [hb (by linarith) (band_full h₁ hg2) (by norm_num)]

theorem near_axis {w : Spec} (ht : total w = 1) (hp : squareSum w ≤ 1)
    (hn : ¬ Valid (prefixFee w)) {g p : ℝ} (hg : 0 ≤ g) (hg2 : g^2 ≤ 2)
    (he : p = 1/(1+g^2)) (h : 0 < g → squareSum w-w 8^2 ≤ optimum g*(1-w 8)^2)
    (hM : 4116/4601 ≤ w 8) :
    g < 0.274 ∧ (15*w 8-7)*p*(1-p) < 4*(1-w 8) := by
  have hlo := (axis_bounds ht hp hn hg2 h).2.2.2.1
  have hu : g < 0.274 := lt_of_not_ge fun h' => hM.not_gt (hlo h')
  refine ⟨hu,?_⟩
  rcases hg.eq_or_lt with hz|hg'
  · have hlt : w 8 + (1-w 8)^2/8 < squareSum w :=
      lt_of_not_ge fun h' => hn (wedge_valid ht h')
    have hm : 0 < 1-w 8 := by linarith only [hlt,hp,sq_nonneg (1-w 8)]
    rw [he,← hz]
    norm_num
    linarith
  have hh := (price_restriction ht hp hn (h hg')).2.1
  have hc : 2*p*(1-p)*(optimum g-1) = 1 := by
    rw [he,axis_formula hg (by linarith),alpha]
    field_simp
    ring
  have hn' : 0 < p := by rw [he]; positivity
  have hp' : 0 < 1-p := by
    rw [he,sub_pos,div_lt_iff₀ (by positivity)]
    linarith only [sq_pos_of_pos hg']
  have hh' := mul_lt_mul_of_pos_left hh (mul_pos hn' hp')
  have hc' := congrArg (fun x : ℝ => x*(1-w 8)) hc
  linarith only [hh',hc']

#print axioms axis_formula
#print axioms price_restriction
#print axioms axis_bounds
#print axioms near_axis
end Qutrit.Residual
