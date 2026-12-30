import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace CenterLine
open Real
theorem root (a b c : ℝ) (ha : 0 < a) (hc : c < 0) :
    ∃ t : ℝ, a + b*t + c*t^2 = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ b^2-4*c*a by
    linarith [sq_nonneg b,mul_neg_of_neg_of_pos hc ha])
  refine ⟨(-b + Real.sqrt (b^2-4*c*a))/(2*c), ?_⟩
  have hn : c ≠ 0 := hc.ne
  generalize Real.sqrt (b^2-4*c*a) = r at *
  field_simp
  linarith

variable {E : Type} [AddCommGroup E] [Module ℝ E]
theorem isotropic (Q : E → ℝ) (A : E →ₗ[ℝ] E)
    (hom : ∀ r x, Q (r • x) = r^2*Q x)
    (pol : ∀ x y, ∃ b : ℝ, ∀ t : ℝ, Q (x+t • y) = Q x + b*t + Q y*t^2)
    (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (ax : A x = 0) (ay : A y = 0)
    (px : 0 ≤ Q x) (ny : Q y ≤ 0) :
    ∃ z, z ≠ 0 ∧ A z = 0 ∧ Q z = 0 := by
  rcases px.eq_or_lt with h|p
  · exact ⟨x,hx,ax,h.symm⟩
  rcases ny.eq_or_lt with h|n
  · exact ⟨y,hy,ay,h⟩
  obtain ⟨b,hb⟩ := pol x y
  obtain ⟨t,ht⟩ := root (Q x) b (Q y) p n
  refine ⟨x+t • y,?_,by simp [ax,ay],by rw [hb,ht]⟩
  intro h
  have he : x = (-t) • y := by simpa using (eq_neg_of_add_eq_zero_left h)
  have hp := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (-t)) n.le
  rw [he,hom] at p
  exact p.not_ge hp

theorem tetra (V c p a s : ℝ) :
    (V+s*c)*(p+s*a) = V*p + s*(V*a+c*p) + s^2*(c*a) := by ring

theorem penalty (a b : ℝ) (ha : 0 ≤ a)
    (h : a + (max b 0)^2 = 0) : a = 0 ∧ b ≤ 0 := by
  have e : (max b 0)^2 = 0 := by linarith [sq_nonneg (max b 0)]
  have f : max b 0 = 0 := by nlinarith
  exact ⟨by linarith, (le_max_left b 0).trans f.le⟩

theorem ray_pos (p x : ℝ) (hx : 0 < x) (h : x^2 ≤ p*x) :
    0 < p := by
  exact pos_of_mul_pos_left (lt_of_lt_of_le (sq_pos_of_pos hx) h) hx.le

theorem ray_neg (p x : ℝ) (hx : x < 0) (h : x^2 ≤ p*x) :
    p < 0 := by
  have hm : (-x)^2 ≤ (-p)*(-x) := by linarith
  exact neg_pos.mp (ray_pos (-p) (-x) (neg_pos.mpr hx) hm)

theorem saturation (n f z rank : ℕ) (inc : rank + f ≤ 2*n-4)
    (cost : n ≤ rank + 2*z + 2) (hn : 4 ≤ n) :
    f + 2 ≤ n + 2*z := by omega

#print axioms root
#print axioms isotropic
#print axioms tetra
#print axioms penalty
#print axioms ray_pos
#print axioms ray_neg
#print axioms saturation
end CenterLine
