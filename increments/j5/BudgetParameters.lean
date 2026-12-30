import BudgetSplit

/-! The two scalar regimes in the negative rank-two perturbation.
All denominators are positive on the main branch. -/
noncomputable section
open scoped Real
namespace Qutrit.U711

def limitC (t h : ℝ) := (1+h*t)*(1+h/t)
def limitM (t h : ℝ) := (1+t)*(t+h)/t
def firstFee (h : ℝ) := (1-h)^2
def secondFee (h g : ℝ) := 4*h*g
def crossFee (t h g : ℝ) := secondFee h g * (t+h)^2 * (1-g)

structure Domain (t h g : ℝ) : Prop where
  tpos : 0 < t
  hpos : 0 < h
  htop : h ≤ 7/40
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

theorem large_t (H : Domain t h g) (hl : 4/5 ≤ h*t) : 32/7 ≤ t := by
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
end Qutrit.U711
