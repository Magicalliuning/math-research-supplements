import BudgetBoxes

/-! Cover the full parameter ranges of the two branches of U711.
Interpolation is applied only in a variable whose quadratic coefficient
is non-positive. -/
noncomputable section
open scoped Real
namespace Qutrit.U711

theorem chord (f : ℝ → ℝ) {x u k : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (hxu : x ≤ u)
    (hk : 0 ≤ k) (h0 : 0 ≤ f 0) (h1 : 0 ≤ f u)
    (he : u*f x = (u-x)*f 0 + x*f u + u*x*(u-x)*k) : 0 ≤ f x := by
  have h := sub_nonneg.mpr hxu
  apply nonneg_of_mul_nonneg_right _ hu
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg h h0) (mul_nonneg hx h1))
    (mul_nonneg (mul_nonneg (mul_nonneg hu.le hx) h) hk)

theorem P_chord {t h z u : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (hz1 : z ≤ 1) (hu : 0 < u) (hhu : h ≤ u) (hp : 0 ≤ P t u z) :
    0 ≤ P t h z := by
  have hk : 0 ≤ t*((t-1)^2+t*(4-(1+z)^2)) := by
    have he : 0 ≤ 4-(1+z)^2 := by nlinarith
    positivity
  have h0 : 0 ≤ P t 0 z := by
    rw [show P t 0 z = (t*z-1)^2 by unfold P; ring]
    exact sq_nonneg _
  exact chord (fun b => P t b z) hh hu hhu hk h0 hp (by unfold P; ring)

theorem P_top {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hr : t ≤ 32/7 ∨ 1/2 ≤ z) : 0 ≤ P t (7/40) z := by
  rcases le_total t 1 with h|h
  · exact box1 ht h hz hz1
  rcases le_total t 2 with h'|h'
  · exact box2 h h' hz hz1
  rcases le_total (1/2) z with hz'|hz'
  · exact box3 h' hz' hz1
  rcases hr with he|he
  · rcases le_total z (1/4) with hk|hk
    · exact box4 h he hz hk
    · exact box5 h he hk hz'
  exact box3 h' he hz1

theorem Q_top {t z : ℝ} (ht : 32/7 ≤ t) (hz : 0 ≤ z) (hz1 : z ≤ 1/2) :
    0 ≤ Q t z := by
  rcases le_total z (1/8) with h|h
  · exact box6 ht hz h
  rcases le_total z (1/4) with k|k
  · exact box7 ht h k
  rcases le_total z (3/8) with l|l
  · exact box8 ht k l
  exact box9 ht l hz1

theorem P_good {t h z : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (hh1 : h ≤ 7/40)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 1/2 ≤ z ∨ h*t ≤ 4/5) :
    0 ≤ P t h z := by
  by_cases htop : t ≤ 32/7 ∨ 1/2 ≤ z
  · exact P_chord ht.le hh hz hz1 (by norm_num) hh1 (P_top ht.le hz hz1 htop)
  push Not at htop
  have he : h ≤ (4/5)/t := (le_div_iff₀ ht).mpr (hr.resolve_left htop.2.not_ge)
  apply P_chord ht.le hh hz hz1 (by positivity) he
  apply nonneg_of_mul_nonneg_right _ ht
  rw [show t * P t (4/5/t) z = Q t z by unfold P Q; field_simp]
  exact Q_top htop.1.le hz htop.2.le

theorem D_good {w h r : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 7/32)
    (hh : 0 ≤ h) (hh1 : h ≤ 7/40) (hr : 1/2 ≤ r) (hr1 : r ≤ 5/7) :
    0 ≤ D w h r := by
  have hk : 0 ≤ 4*(1-r^2)*(1-r)^2*w^2 := by
    have he : 0 ≤ 1-r^2 := by nlinarith
    positivity
  have hh0 : 0 ≤ D w 0 r := by
    rcases le_total r (3/5) with he|he
    · exact box11 hw hw1 hr he
    · exact (sq_nonneg _).trans (sub_nonneg.mp (box12 hw he hr1))
  have hh2 : 0 ≤ D w (7/40) r := by
    rcases le_total r (3/5) with he|he
    · exact box13 hw hw1 hr he
    · exact (sq_nonneg _).trans (sub_nonneg.mp (box14 hw he hr1))
  exact chord (fun b => D w b r) hh (by norm_num) hh1 hk hh0 hh2 (by unfold D; ring)

#print axioms P_good
#print axioms D_good
end Qutrit.U711
