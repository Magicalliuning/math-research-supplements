import EightRanges
import ListPencils

/-! Dispersion of the first eight entries of a two-qutrit spectrum.
Only the pencil H x 6 5 is needed for the upper bound. Compare
a22886, Section 6, where a factor 6 is used on a restricted range. -/
noncomputable section
namespace Qutrit.Ranges
open Qutrit.CommonList

theorem first_bound {x : Spec} (hp : (H x 6 5).PosSemidef) :
    x 0 ≤ x 8 + x 5 + x 7 := by
  have h := (halfForm_psd ..).mp hp ![1,1,0]
  change 0 ≤ x 8*1^2 + x 5*1^2 + x 3*0^2 - (x 0-x 7)*(1*1) -
    (x 1-x 6)*(1*0) - (x 2-x 4)*(1*0) at h
  linarith only [h]

theorem no_mass {x : Spec} (ho : Antitone x) (hx : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) (hz : x 3+x 5 = 0) : x = 0 := by
  have h₇ := ho (by decide : (5 : Fin 9) ≤ 7)
  have h₈ := ho (by decide : (7 : Fin 9) ≤ 8)
  have h₃ := ho (by decide : (3 : Fin 9) ≤ 5)
  have h₀ := first_bound hp
  funext i
  change x i = 0
  have hl : x 8 ≤ x i := ho (Fin.le_last i)
  linarith only [h₇,h₈,h₃,h₀,hx,hz,ho (Fin.zero_le i),hl]

theorem two_ranges {x : Spec} (ho : Antitone x) (hx : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) :
    spans x ≤ 2*x 8*(x 3+x 5) := by
  let u := x 0-x 7
  let v := x 1-x 6
  let t := x 3+x 5
  have hv : 0 ≤ v := sub_nonneg.mpr (ho (by decide))
  have hvu : v ≤ u := by
    unfold u v
    linarith only [ho (by decide : (0 : Fin 9) ≤ 1),ho (by decide : (6 : Fin 9) ≤ 7)]
  have hu := hv.trans hvu
  have ht : 0 ≤ t := add_nonneg (hx.trans (ho (by decide))) (hx.trans (ho (by decide)))
  rcases ht.eq_or_lt with hz|hpos
  · have hzero := no_mass ho hx hp hz.symm
    simp [hzero,spans]
  have h := (halfForm_psd ..).mp hp ![t,u,v]
  have he : 0 ≤ x 8*t^2 + x 5*u^2 + x 3*v^2 - u*(t*u) - v*(t*v) - (x 2-x 4)*(u*v) := by
    exact h
  have h₁ := mul_nonneg (sub_nonneg.mpr (ho (by decide : (2 : Fin 9) ≤ 4))) (mul_nonneg hu hv)
  have h₂ := mul_nonneg (sub_nonneg.mpr (ho (by decide : (3 : Fin 9) ≤ 5)))
    (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu 2))
  apply le_of_mul_le_mul_left _ hpos
  change t * (u^2+v^2) ≤ t * (2*x 8*t)
  unfold t at he ⊢
  linear_combination 2*he + 2*h₁ + h₂

theorem spread_four {x : Spec} (ho : Antitone x) (hx : 0 ≤ x 8)
    (hp : (H x 6 5).PosSemidef) :
    spread x ≤ 4*average x*x 8 := by
  have h₇ : 0 ≤ x 7 := hx.trans (ho (by decide))
  have ht : 0 ≤ x 3+x 5 := add_nonneg (h₇.trans (ho (by decide))) (h₇.trans (ho (by decide)))
  rcases ht.eq_or_lt with hz|hpos
  · have hzero := no_mass ho hx hp hz.symm
    simp [hzero,spread,average,firstSum]
  have hm : 0 ≤ average x := div_nonneg
    (Finset.sum_nonneg fun i _ => hx.trans (ho (Fin.le_last i.castSucc))) (by norm_num)
  apply le_of_mul_le_mul_left _ hpos
  linear_combination weighted_range ho h₇ + mul_le_mul_of_nonneg_left
    (two_ranges ho hx hp) (show 0 ≤ 2*average x by positivity)

theorem feasible_spread {x : Spec} (h : Feasible x) :
    spread x ≤ 4*average x*x 8 :=
  spread_four h.1 (h.2.1 8) h.2.2.2

#print axioms first_bound
#print axioms two_ranges
#print axioms spread_four
#print axioms feasible_spread
end Qutrit.Ranges
