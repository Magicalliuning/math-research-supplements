import SquareBudget

noncomputable section
namespace SquareBudget

def box (p x : ℝ) : ℝ := if x ≤ 1-2*p then 1/(1-p) else 0

theorem box_residual {p w x : ℝ} (hp : 0 ≤ p) (hw : p ≤ w) (hw' : w < 1)
    (hl : -1 ≤ x) (hr : x ≤ 1) :
    -lower w ≤ box p x - (1-3*p*x) ∧ box p x - (1-3*p*x) ≤ upper w := by
  have hm := upper_mono hp hw hw'
  have hpos : 0 < 1-p := by linarith
  have h : 0 ≤ w := hp.trans hw
  have hrw : 1 ≤ lower w := by
    unfold lower
    exact le_add_of_nonneg_right (by positivity)
  unfold box
  split_ifs with hs
  · constructor
    · have hb : 3*p ≤ 1/(1-p) := by
        rw [le_div_iff₀ hpos]
        nlinarith [sq_nonneg (2*p-1)]
      nlinarith [mul_le_mul_of_nonneg_left hl hp]
    · have he : 1/(1-p)-1 = p/(1-p) := by field_simp; ring
      unfold upper at hm ⊢
      linarith only [he,hm,mul_le_mul_of_nonneg_left hs hp]
  · constructor
    · unfold lower
      have ha : -x ≤ max (2*w-1) 0 := by
        exact le_trans (by linarith : -x ≤ 2*w-1) (le_max_left _ _)
      linarith only [mul_le_mul_of_nonneg_left ha hp,
        mul_le_mul_of_nonneg_right hw (le_max_right (2*w-1) 0)]
    · have ha : 3*p-1 ≤ upper p := by
        unfold upper
        have hb : 6*p^2*(1-p) ≤ 1 := by
          nlinarith only [mul_nonneg (by linarith : 0 ≤ 3*p+1) (sq_nonneg (3*p-2))]
        field_simp
        linarith only [hb]
      linarith only [ha,hm,mul_le_mul_of_nonneg_left hr hp]

theorem factorization (a b X Y s z : ℝ) :
    1-X*Y = -X*(Y-(1-3*b*z))-(X-(1-3*a*s))*(1-3*b*z)
      -9*a*b*s*z+3*a*s+3*b*z := by ring

theorem positive_part {c r u v : ℝ} 
    (hr : -v ≤ r) (hr' : r ≤ u) : r*c ≤ u*c + (u+v)*max (-c) 0 := by
  rcases le_total c 0 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ -c)]
    linarith only [mul_le_mul_of_nonpos_right hr h]
  · rw [max_eq_right (by linarith : -c ≤ 0)]
    linarith only [mul_le_mul_of_nonneg_right hr' h]

theorem opposite_boxes {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3/4) (hq : 0 ≤ q)
    (hq' : q ≤ 3/4) (x : ℝ) :
    q*box p x + p*box q (-x) ≤ 2*(p+q) := by
  have hl : 0 < 1-p := by linarith
  have hr : 0 < 1-q := by linarith
  have lone {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 3/4) (hb : 0 ≤ b) (hb' : b ≤ 3/4) :
      b*(1/(1-a)) ≤ 2*(a+b) := by
    have hh : 0 < 1-a := by linarith
    rw [← mul_div_assoc,div_le_iff₀ hh]
    rcases le_total a (1/2) with h|h
    · nlinarith [mul_nonneg ha hh.le,mul_nonneg hb (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha') (by linarith : 0 ≤ 4*a+2),
        mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ 2*a-1)]
  unfold box
  split_ifs with h₁ h₂ h₃
  · have hh : 0 ≤ 1-p-q := by linarith
    field_simp
    linarith only [mul_nonneg (add_nonneg (mul_nonneg hp hr.le) (mul_nonneg hq hl.le)) hh]
  · linarith only [lone hp hp' hq hq']
  · linarith only [lone hq hq' hp hp']
  · linarith

#print axioms box_residual
#print axioms factorization
#print axioms opposite_boxes
end SquareBudget
