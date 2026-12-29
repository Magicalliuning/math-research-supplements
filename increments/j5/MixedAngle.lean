import Weights
/-! Uniform bounds for mixed tests in Li–Wang U117, source b98fc8ab.
The numerical variables in this file are real scalars. In particular, the
two different bounds on the contracted operator must both be supplied. -/
noncomputable section
open scoped Real
namespace Qutrit.U117

theorem combine_projections {c m X Y : ℝ}
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : c^2 ≤ (1-m)*X) (hb : c^2 ≤ (1+m)*Y) :
    2*c^2 ≤ X+Y := by
  rcases hm1.eq_or_lt with he|he
  · rw [he] at ha
    nlinarith
  have hp : 0 < (1-m)*(1+m) := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+m by linarith),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-m by linarith),sq_nonneg (m*c)]

theorem contracted_budget {u p v q m A B X Z l : ℝ}
    (hup : u^2+p^2=1) (hvq : v^2+q^2=1)
    (ha : A^2 ≤ u^2-X) (hm : A ≤ √m) (hb : B^2 = q^2-Z)
    (hl : √(1-l) ≤ A*v + p*B) :
    X+Z+(max 0 (v-√m))^2 ≤ 2*(1-√(1-l)) := by
  have hv : (max 0 (v-√m))^2 ≤ (v-A)^2 := by
    rcases le_total (v-√m) 0 with h|h
    · rw [max_eq_left h]; nlinarith [sq_nonneg (v-A)]
    · rw [max_eq_right h]
      exact pow_le_pow_left₀ h (by linarith) _
  linarith only [hv,hup,hvq,ha,hb,hl,sq_nonneg (p-B)]

theorem rough_angle {p v q m A B Z l c ρ : ℝ}
    (hp : p^2 ≤ 1) (hvq : v^2+q^2 = 1) (ha : A^2 ≤ m) (hb : B^2 = q^2 - Z)
    (hl : √(1-l) ≤ A*v+p*B) (hl1 : l ≤ 1)
    (hr : ρ^2 ≤ v^2*(1-m)+Z) (hc : c^2 ≤ ρ^2) :
    2*c^2-1 ≤ l := by
  have hw : A^2*v^2+B^2 ≤ 1-c^2 := by
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg v),hb,hr,hc,hvq]
  have hpos : 0 ≤ A^2*v^2+B^2 := by positivity
  have hq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  rw [Real.sq_sqrt (sub_nonneg.mpr hl1)] at hq
  linarith only [hq,hw,sq_nonneg (B-p*A*v),mul_le_mul_of_nonneg_right hp hpos]

theorem loss_linear {l : ℝ} (hn : 0 ≤ l) (hl : l ≤ 3/4) :
    2*(1-√(1-l)) ≤ 4*l/3 := by
  have h := Real.sq_sqrt (by linarith : 0 ≤ 1-l)
  have hp : 1/2 ≤ √(1-l) := by nlinarith [Real.sqrt_nonneg (1-l)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1-√(1-l) by nlinarith)]

theorem mixed_angle {c X Y l h H : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hll : 2*c^2-1 ≤ l) (hhh : 2*c^2-1 ≤ h)
    (hx : X ≤ 2*(1-√(1-l))) (hy : Y ≤ 2*(1-√(1-h)))
    (hc : 2*c^2 ≤ X+Y) (he : l+h=2*H) : 3*c^2/4 ≤ H := by
  by_contra! he'
  have hl' : l ≤ 3/4 := by linarith
  have hh' : h ≤ 3/4 := by linarith
  linarith [loss_linear hl hl',loss_linear hh hh']

#print axioms mixed_angle
end Qutrit.U117

namespace Qutrit.U117
open scoped Real

/-- Combine a bound on the residual inner product and both missing squared
norms. This proves the scalar geometric input of angle_bound without adding
vectors in two auxiliary dimensions. -/
theorem scalar_geometry {l h m n ρ : ℝ}
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ham : l+m ≤ 1) (hbn : h+n ≤ 1)
    (hr : √l*√h ≤ ρ + √(1-l-m)*√(1-h-n)) :
    l*h ≤ (max 0 (ρ-√(m*n)) + √(1-l)*√(1-h))^2 := by
  have ha : 0 ≤ 1-l-m := by linarith
  have hb : 0 ≤ 1-h-n := by linarith
  have hs : √m*√n + √(1-l-m)*√(1-h-n) ≤ √(1-l)*√(1-h) := by
    have h1 : (√m)^2 + (√(1-l-m))^2 = 1-l := by
      rw [Real.sq_sqrt hm,Real.sq_sqrt ha]; ring
    have h2 : (√n)^2 + (√(1-h-n))^2 = 1-h := by
      rw [Real.sq_sqrt hn,Real.sq_sqrt hb]; ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ 1-l),
      Real.sq_sqrt (by linarith : 0 ≤ 1-h)]
    calc
      _ ≤ ((√m)^2+(√(1-l-m))^2)*((√n)^2+(√(1-h-n))^2) := by
        linarith only [sq_nonneg (√m*√(1-h-n)-√n*√(1-l-m))]
      _ = _ := by rw [h1,h2]
  have hc := le_max_right (0 : ℝ) (ρ-√(m*n))
  rw [Real.sqrt_mul hm] at hc
  have hd : √l*√h ≤ max 0 (ρ-√(m*n)) + √(1-l)*√(1-h) := by
    rw [Real.sqrt_mul hm]
    linarith
  have hp := pow_le_pow_left₀ (by positivity) hd 2
  rwa [mul_pow,Real.sq_sqrt hl,Real.sq_sqrt hh] at hp

#print axioms scalar_geometry
end Qutrit.U117
