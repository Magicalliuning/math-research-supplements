import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Two independent parameters for the anchored degree-six certificate.
The four moments are taken in the positive variable t = s - x. -/
noncomputable section
namespace Clone2.Sextic

structure Data where
  base : ℝ
  d0 : ℝ
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ

namespace Data
variable (m : Data)

def cost (a b : ℝ) := m.base - 2*(a*m.d0+b*m.d1)+a^2*m.d1+2*a*b*m.d2+b^2*m.d3

def det := m.d1*m.d3-m.d2^2

def spread := m.d0*m.d2-m.d1^2

def numerator := m.det*m.base - (m.d0^2*m.d3-2*m.d0*m.d1*m.d2+m.d1^3)

def aStar := (m.d0*m.d3-m.d1*m.d2)/m.det

def bStar := -m.spread/m.det

def regular := 0 ≤ m.d1 ∧ 0 ≤ m.det ∧ 0 ≤ m.spread ∧
  (m.d1 = 0 → m.d0 = 0 ∧ m.d2 = 0 ∧ m.d3 = 0) ∧ (m.det = 0 → m.spread = 0)

def passes := if m.d1 = 0 then m.base ≤ 0 else if m.det = 0 then
    m.d1*m.base ≤ m.d0^2 else m.numerator ≤ 0

theorem complete (a b : ℝ) :
    m.d1*(m.det*m.cost a b-m.numerator) =
      m.det*(m.d1*a+m.d2*b-m.d0)^2+(m.det*b+m.spread)^2 := by
  unfold numerator det cost spread
  ring

theorem attain (hd : 0 < m.d1) (hv : 0 < m.det) :
    m.det*m.cost m.aStar m.bStar = m.numerator := by
  have ha : m.d1*m.aStar+m.d2*m.bStar-m.d0 = 0 := by
    unfold aStar bStar
    field_simp
    unfold spread det
    ring
  have hb : m.det*m.bStar+m.spread = 0 := by
    rw [bStar,mul_div_cancel₀ _ hv.ne',neg_add_cancel]
  have e := m.complete m.aStar m.bStar
  rw [ha,hb] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa using e :
    m.d1*(m.det*m.cost m.aStar m.bStar-m.numerator) = 0)).resolve_left hd.ne')

theorem criterion (hr : m.regular) :
    m.passes ↔ ∃ a b, m.cost a b ≤ 0 := by
  obtain ⟨h1,hv,_,hz,hs⟩ := hr
  unfold passes
  split_ifs with h0 h2
  · obtain ⟨hu,hw,ht⟩ := hz h0
    simp [cost,hu,h0,hw,ht]
  · have hp := lt_of_le_of_ne h1 (Ne.symm h0)
    have he (a b : ℝ) : m.d1*m.cost a b = m.d1*m.base-m.d0^2 +
        (m.d1*a+m.d2*b-m.d0)^2 := by
      have hu := hs h2
      unfold cost
      unfold det at h2
      unfold spread at hu
      linear_combination b^2*h2 + 2*b*hu
    constructor
    · intro h
      refine ⟨m.d0/m.d1,0,?_⟩
      apply (mul_le_mul_iff_right₀ hp).mp
      rw [he,mul_div_cancel₀ _ h0]
      linarith
    · rintro ⟨a,b,h⟩
      linarith only [he a b, mul_nonpos_of_nonneg_of_nonpos hp.le h,
        sq_nonneg (m.d1*a+m.d2*b-m.d0)]
  · have hp := lt_of_le_of_ne h1 (Ne.symm h0)
    have hq := lt_of_le_of_ne hv (Ne.symm h2)
    constructor
    · intro h
      exact ⟨m.aStar,m.bStar,nonpos_of_mul_nonpos_right ((m.attain hp hq).trans_le h) hq⟩
    · rintro ⟨a,b,h⟩
      have ha : 0 ≤ m.det*m.cost a b-m.numerator := by
        apply nonneg_of_mul_nonneg_right _ hp
        rw [m.complete]
        positivity
      linarith only [ha,mul_nonpos_of_nonneg_of_nonpos hv h]

theorem benefit (hd : 0 < m.d1) (hv : 0 < m.det) :
    m.cost (m.d0/m.d1) 0 - m.cost m.aStar m.bStar =
      m.spread^2/(m.d1*m.det) := by
  have e := m.complete (m.d0/m.d1) 0
  rw [mul_div_cancel₀ _ hd.ne',← m.attain hd hv] at e
  rw [eq_div_iff (mul_pos hd hv).ne']
  linarith only [e]

end Data
end Clone2.Sextic
