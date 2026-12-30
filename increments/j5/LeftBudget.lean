import BudgetPhysical
import LeftDomains

/-! Two scalar regimes on the larger left-arc domain of U171.
All denominators are positive on the main branch. -/
noncomputable section
open scoped Real
namespace Qutrit.U171

open Qutrit.U711

structure Domain (t h g : ℝ) : Prop where
  tpos : 0 < t
  hpos : 0 < h
  htop : h ≤ 1/4
  glo : 1/2 ≤ g
  ghi : g ≤ 1

variable {t h g : ℝ}

theorem Domain.apos (H : Domain t h g) : 0 < firstFee h :=
  sq_pos_of_pos (by linarith [H.htop])

theorem Domain.bpos (H : Domain t h g) : 0 < secondFee h g := by
  have h1 := H.hpos
  have h2 : 0 < g := by linarith [H.glo]
  unfold secondFee; positivity

theorem Domain.diffC (H : Domain t h g) :
    limitC t h - firstFee h = h*(1+t)^2/t := by
  have ht := H.tpos
  unfold limitC firstFee
  field_simp; ring

theorem Domain.budget (H : Domain t h g) : firstFee h + secondFee h g ≤ limitC t h := by
  rw [add_comm,← le_sub_iff_add_le,H.diffC,le_div_iff₀ H.tpos,secondFee]
  linarith only [mul_nonneg H.hpos.le (sq_nonneg (1-t)),
    mul_nonneg (mul_pos H.hpos H.tpos).le (sub_nonneg.mpr H.ghi)]

theorem Domain.order (H : Domain t h g) : limitC t h ≤ limitM t h := by
  have h1 : 0 ≤ (t+h)*(1-h) := mul_nonneg (by linarith [H.tpos,H.hpos]) (by linarith [H.htop])
  have ht := H.tpos
  apply sub_nonneg.mp
  rw [show limitM t h-limitC t h = (t+h)*(1-h) by unfold limitM limitC; field_simp; ring]
  exact h1

theorem top_split (H : Domain t h g) (hr : 3/4 ≤ g ∨ h*t ≤ 4/5) :
    Costs (limitC t h) (limitM t h) (firstFee h) (secondFee h g) (crossFee t h g) := by
  apply easy_split H.apos H.bpos H.budget
  apply sub_nonneg.mp
  have ht := H.tpos
  have hp := P_good ht H.hpos.le H.htop (z:=2*g-1) (by linarith [H.glo])
    (by linarith [H.ghi]) (hr.imp_left fun he => by linarith)
  have he : limitC t h*(limitC t h-firstFee h-secondFee h g)*(limitM t h-limitC t h) -
      crossFee t h g*(limitC t h-secondFee h g) =
      h*(t+h)^2/t^2 * P t h (2*g-1) := by
    unfold limitC limitM crossFee secondFee firstFee P
    field_simp; ring
  rw [he]
  exact mul_nonneg (div_nonneg (mul_nonneg H.hpos.le (sq_nonneg _)) (sq_nonneg _)) hp

theorem large_t (H : Domain t h g) (hl : 4/5 ≤ h*t) : 16/5 ≤ t := by
  linarith only [hl,mul_le_mul_of_nonneg_right H.htop H.tpos.le]

theorem m_low (H : Domain t h g) : 1+t ≤ limitM t h := by
  rw [limitM,le_div_iff₀ H.tpos]
  linarith only [mul_nonneg (show 0 ≤ 1+t by linarith [H.tpos]) H.hpos.le]

theorem middle_order (H : Domain t h g) (hl : 4/5 ≤ h*t) :
    firstFee h * (limitC t h-firstFee h) ≤ secondFee h g * (limitM t h-secondFee h g) := by
  have ht := large_t H hl
  have ha : firstFee h ≤ 1 := by unfold firstFee; nlinarith [H.htop,H.hpos]
  have hb : 2*h ≤ secondFee h g := by
    unfold secondFee
    linarith only [mul_le_mul_of_nonneg_left H.glo H.hpos.le]
  have hs : secondFee h g ≤ 1 := by
    unfold secondFee
    linarith only [H.htop,mul_le_mul_of_nonneg_left H.ghi H.hpos.le]
  rw [H.diffC]
  calc
    _ ≤ 1 * (h*(1+t)^2/t) := mul_le_mul_of_nonneg_right ha
      (div_nonneg (mul_nonneg H.hpos.le (sq_nonneg _)) H.tpos.le)
    _ ≤ (2*h) * t := by
      rw [one_mul,div_le_iff₀ H.tpos]
      have hh : (1+t)^2 ≤ 2*t^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hh H.hpos.le]
    _ ≤ _ := mul_le_mul hb (by linarith [m_low H]) H.tpos.le H.bpos.le

#print axioms top_split
#print axioms middle_order
theorem cap_corner (H : Domain t h g) (hl : 4/5 ≤ h*t) :
    firstFee h * (3*h) * (limitM t h - 3*h) ≤
      (limitC t h - 3*h)^2 * (limitC t h - firstFee h) := by
  have he : J h (h*t-4/5) = h^3*t^3 *
      ((limitC t h - 3*h)^2 * (limitC t h - firstFee h) -
       firstFee h * (3*h) * (limitM t h - 3*h)) := by
    have ht := H.tpos
    unfold J limitC limitM firstFee
    dsimp only
    field_simp
    ring
  have hp := box10 H.hpos.le H.htop (sub_nonneg.mpr hl)
  rw [he] at hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp
    (mul_pos (pow_pos H.hpos _) (pow_pos H.tpos _)))

theorem cap_middle (H : Domain t h g) (hl : 4/5 ≤ h*t) (hg : g ≤ 3/4) :
    firstFee h * secondFee h g * (limitM t h - secondFee h g) ≤
      (limitC t h - secondFee h g)^2 * (limitC t h - firstFee h) := by
  have h1 : secondFee h g ≤ 3*h := by
    rw [secondFee]
    linarith only [mul_le_mul_of_nonneg_left hg H.hpos.le]
  have h2 : 0 ≤ limitM t h - (secondFee h g + 3*h) := by
    linarith [m_low H,large_t H hl,H.htop]
  have h3 : 0 ≤ limitC t h - 3*h := by
    have hc : 1 ≤ limitC t h := by
      have ht := H.tpos
      have hh := H.hpos
      exact one_le_mul_of_one_le_of_one_le (by linarith [mul_nonneg hh.le ht.le])
        (by linarith [div_nonneg hh.le ht.le])
    linarith [H.htop]
  calc
    _ ≤ firstFee h * (3*h) * (limitM t h - 3*h) := by
      linarith only [mul_nonneg H.apos.le (mul_nonneg (sub_nonneg.mpr h1) h2)]
    _ ≤ _ := (cap_corner H hl).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h3 (sub_le_sub_left h1 _) _)
        (by linarith [H.budget,H.bpos]))

theorem det_middle (H : Domain t h g) (hl : 4/5 ≤ h*t) (hg : g ≤ 3/4) :
    (√(firstFee h*secondFee h g)+√(crossFee t h g))^2 ≤
      (limitC t h-firstFee h)*(limitM t h-secondFee h g) := by
  have ht := H.tpos
  have hh := H.hpos
  let r := √(1-g)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 1-g := Real.sq_sqrt (sub_nonneg.mpr H.ghi)
  have hlo : 1/2 ≤ r := by nlinarith
  have hhi : r ≤ 5/7 := by nlinarith [H.glo]
  have hw : 1/t ≤ 5/16 := (div_le_iff₀ ht).mpr (by linarith [large_t H hl])
  have hp := D_good (by positivity) hw hh.le H.htop hlo hhi
  have hA : 0 ≤ 1-h := by linarith [H.htop]
  have he1 : √(firstFee h*secondFee h g) = (1-h)*√(secondFee h g) := by
    rw [firstFee,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hA]
  have he2 : √(crossFee t h g) = √(secondFee h g)*(t+h)*r := by
    rw [crossFee,Real.sqrt_mul (mul_nonneg H.bpos.le (sq_nonneg _)),
      Real.sqrt_mul H.bpos.le,Real.sqrt_sq (by positivity)]
  rw [he1,he2,show (1-h)*√(secondFee h g) + √(secondFee h g)*(t+h)*r =
    √(secondFee h g)*(1-h+(t+h)*r) by ring,mul_pow,Real.sq_sqrt H.bpos.le]
  have hg' : g = 1-r^2 := by linarith
  have he : (limitC t h-firstFee h)*(limitM t h-secondFee h g) -
      secondFee h g*(1-h+(t+h)*r)^2 = h*t^2 * D (1/t) h r := by
    rw [hg']
    unfold limitC firstFee limitM secondFee D
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (by positivity : 0 ≤ h*t^2) hp)

theorem costs_all (H : Domain t h g) :
    Costs (limitC t h) (limitM t h) (firstFee h) (secondFee h g) (crossFee t h g) := by
  by_cases he : 3/4 ≤ g ∨ h*t ≤ 4/5
  · exact top_split H he
  push Not at he
  have hp : 0 ≤ crossFee t h g :=
    mul_nonneg (mul_nonneg H.bpos.le (sq_nonneg _)) (sub_nonneg.mpr H.ghi)
  have hs := middle_split H.apos H.bpos (Real.sqrt_nonneg (crossFee t h g)) H.budget H.order
    (middle_order H he.2.le) (cap_middle H he.2.le he.1.le) (det_middle H he.2.le he.1.le)
  rwa [Real.sq_sqrt hp] at hs

#check costs_all
#print axioms cap_middle
#print axioms det_middle
#print axioms costs_all
end Qutrit.U171
