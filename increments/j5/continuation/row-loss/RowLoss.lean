import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar part of the weakest Schmidt row truncation for 162.
Compare Pei Li and Bang-Hai Wang, analytic note c5aad4aa. The two
nontrivial input inequalities are a product-phase average and the
last component of the eigenvalue equation with two-entry estimates. -/
noncomputable section
open scoped Real
namespace Qutrit.RowLoss

theorem two_cs (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x*√a+y*√b ≤ √((x^2+y^2)*(a+b)) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  have h : (x*√a+y*√b)^2 + (x*√b-y*√a)^2 =
      (x^2+y^2)*((√a)^2+(√b)^2) := by ring
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb] at h
  linarith only [h,sq_nonneg (x*√b-y*√a)]

theorem sum_roots {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(a*c)+√(b*d) ≤ √((a+b)*(c+d)) := by
  have h := two_cs (√a) (√b) hc hd
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb] at h
  rwa [Real.sqrt_mul ha,Real.sqrt_mul hb]

structure Trial (m : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  z0 : 0 ≤ z
  zy : z ≤ y
  yx : y ≤ x
  unit : x^2+y^2+z^2 = 1
  p : ℝ
  q : ℝ
  d : ℝ
  e : ℝ
  r : ℝ
  s : ℝ
  u : ℝ
  v : ℝ
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  ordered : u+v ≤ r+s
  trace : p+q+d+e+r+s+u+v = 1
  phase : m ≤ x*y*e + x*z*(r+u) + y*z*(s+v)
  link : (m+d)*z ≤ x*(√(d*p)+√(r*u))+y*(√(d*q)+√(s*v))

namespace Trial
variable {m : ℝ} (D : Trial m)

def weak := D.d+D.r+D.s
def aux := D.p+D.q+D.u+D.v

theorem w_nonneg : 0 ≤ D.weak := add_nonneg (add_nonneg D.d0 D.r0) D.s0

theorem w_le : D.weak ≤ 1 := by
  unfold weak
  linarith only [D.trace,D.p0,D.q0,D.u0,D.v0,D.e0]

theorem unit_bounds : 0 ≤ D.y ∧ 0 ≤ D.x ∧ D.x ≤ 1 ∧ D.y ≤ 1 ∧ 0 < 1-D.z^2 := by
  have hy := D.z0.trans D.zy
  have hx := hy.trans D.yx
  have hxx : D.x ≤ 1 := by nlinarith only [D.unit,sq_nonneg D.y,sq_nonneg D.z]
  have hyy := D.yx.trans hxx
  have hz : 0 < 1-D.z^2 := by
    nlinarith only [D.unit,pow_le_pow_left₀ D.z0 D.zy 2,sq_nonneg D.x]
  exact ⟨hy,hx,hxx,hyy,hz⟩

theorem pair_bound : m ≤ D.x*D.y := by
  obtain ⟨hy,hx,_⟩ := D.unit_bounds
  have hl := mul_le_mul_of_nonneg_left D.zy hx
  have hr := (mul_le_mul_of_nonneg_left D.zy hy).trans (mul_le_mul_of_nonneg_right D.yx hy)
  have h1 := mul_le_mul_of_nonneg_right hl (add_nonneg D.r0 D.u0)
  have h2 := mul_le_mul_of_nonneg_right hr (add_nonneg D.s0 D.v0)
  have h3 := mul_le_mul_of_nonneg_left (show D.e+D.r+D.s+D.u+D.v ≤ 1 by
    linarith only [D.trace,D.p0,D.q0,D.d0]) (mul_nonneg hx hy)
  linarith only [D.phase,h1,h2,h3]

theorem small_last (hm : 0 < m) (h5 : 1 ≤ 5*m^2) : 2*D.z ≤ D.y := by
  obtain ⟨hy,hx,_⟩ := D.unit_bounds
  have hx' := pos_of_mul_pos_left (hm.trans_le D.pair_bound) hy
  have ha := pow_le_pow_left₀ hm.le D.pair_bound 2
  have hb : D.x^2*(D.y^2+D.z^2) ≤ 1/4 := by
    linear_combination D.x^2 * D.unit + sq_nonneg (D.x^2-1/2)
  apply le_of_mul_le_mul_left _ hx'
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  linarith only [h5,ha,hb]

theorem phase_loss (hm : 0 < m) (h5 : 1 ≤ 5*m^2) :
    D.aux ≤ (1-D.z^2)*(1-2*m) := by
  obtain ⟨hy,hx,_,_,hz⟩ := D.unit_bounds
  have hs := D.small_last hm h5
  have hr : 2*(D.x*D.z) ≤ D.x*D.y := by
    linear_combination mul_le_mul_of_nonneg_left hs hx
  have hl : 2*(D.y*D.z) ≤ D.x*D.y := by
    linarith only [hr,mul_le_mul_of_nonneg_right D.yx D.z0]
  have hall : 2*m ≤ D.x*D.y*(2*D.e+D.r+D.u+D.s+D.v) := by
    linarith only [D.phase,mul_le_mul_of_nonneg_right hr (add_nonneg D.r0 D.u0),
      mul_le_mul_of_nonneg_right hl (add_nonneg D.s0 D.v0)]
  have hmass : 2*D.e+D.r+D.u+D.s+D.v ≤ 2*(1-D.aux) := by
    unfold aux
    linarith only [D.trace,D.ordered,D.d0]
  have hxy : 2*(D.x*D.y) ≤ 1-D.z^2 := by linarith only [D.unit,sq_nonneg (D.x-D.y)]
  have h0 : 0 ≤ 1-D.aux := by linarith only [hmass,D.e0,D.r0,D.s0,D.u0,D.v0]
  have ht : 2*m ≤ (1-D.z^2)*(1-D.aux) := by
    linarith only [hall,mul_le_mul_of_nonneg_left hmass (mul_nonneg hx hy),
      mul_le_mul_of_nonneg_right hxy h0]
  have hm1 : 0 ≤ 1-2*m := by linarith only [D.pair_bound,hxy,sq_nonneg D.z]
  have hm2 : 0 ≤ 4*m-1 := by nlinarith only [h5,hm]
  have hslack := mul_nonneg (sq_nonneg D.z) (add_nonneg hm2 (mul_nonneg hm1 (sq_nonneg D.z)))
  apply le_of_mul_le_mul_left _ hz
  linarith only [ht,hslack]

theorem link_square (hm : 0 < m) : (m+D.d)^2 * D.z^2 ≤ D.weak * D.aux := by
  obtain ⟨hy,hx,hx1,hy1,_⟩ := D.unit_bounds
  have hp := D.p0
  have hq := D.q0
  have hd := D.d0
  have hdiag : D.x * √(D.d*D.p) + D.y * √(D.d*D.q) ≤ √(D.d*(D.p+D.q)) := by
    refine (two_cs D.x D.y (by positivity) (by positivity)).trans (Real.sqrt_le_sqrt ?_)
    rw [← mul_add]
    exact mul_le_of_le_one_left (by positivity) (by linarith only [D.unit,sq_nonneg D.z])
  have hoff : D.x * √(D.r*D.u) + D.y * √(D.s*D.v) ≤ √((D.r+D.s)*(D.u+D.v)) :=
    (add_le_add (mul_le_of_le_one_left (Real.sqrt_nonneg _) hx1)
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hy1)).trans
      (sum_roots D.r0 D.s0 D.u0 D.v0)
  have hs := sum_roots D.d0 (add_nonneg D.r0 D.s0) (add_nonneg D.p0 D.q0) (add_nonneg D.u0 D.v0)
  have hh : (m+D.d)*D.z ≤ √(D.weak*D.aux) := by
    have he : D.weak*D.aux = (D.d+(D.r+D.s))*((D.p+D.q)+(D.u+D.v)) := by unfold weak aux; ring
    rw [he]
    linarith only [D.link,hdiag,hoff,hs]
  have hn : 0 ≤ D.aux := add_nonneg (add_nonneg (add_nonneg hp hq) D.u0) D.v0
  have hpos := mul_nonneg D.w_nonneg hn
  have hleft : 0 ≤ (m+D.d)*D.z := by
    exact mul_nonneg (by linarith) D.z0
  have h := pow_le_pow_left₀ hleft hh 2
  rwa [mul_pow,Real.sq_sqrt hpos] at h

theorem truncation (hm : 0 < m) (h5 : 1 ≤ 5*m^2) :
    (m+D.d)*D.z^2/(1-D.z^2) ≤ (1-2*m)/m * D.weak := by
  have hp := D.unit_bounds.2.2.2.2
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc m ((1-2*m)/m * D.weak), ← mul_assoc m ((1-2*m)/m),
    mul_div_cancel₀ _ hm.ne']
  have h₁ := mul_le_mul_of_nonneg_right (show m*(m+D.d) ≤ (m+D.d)^2 by
    nlinarith only [hm,D.d0]) (sq_nonneg D.z)
  have h₂ := mul_le_mul_of_nonneg_left (D.phase_loss hm h5) D.w_nonneg
  linarith only [h₁,D.link_square hm,h₂]

#print axioms small_last
#print axioms phase_loss
#print axioms link_square
#print axioms truncation
end Trial
end Qutrit.RowLoss
