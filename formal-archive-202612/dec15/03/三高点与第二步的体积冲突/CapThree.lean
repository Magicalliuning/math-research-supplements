import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace CapThree

def cheb (t : ℚ) := 16*t^5 - 20*t^3 + 5*t

theorem direction :
    let t : ℚ := 82727/100000
    let k : ℚ := 1+(16/100)^2
    81/100 < t ∧ cheb t < 0 ∧ k*(cheb t)^2 < 1 ∧
    k*t^10 < (3924/10000)^2 ∧ (5:ℚ)*25 < (64*(34657/100000)-11)^2 := by
  decide +kernel

theorem slope {x y : ℝ} (hx : 1306/1000 ≤ 1+x)
    (hb : x ≤ 34657/100000) (hs : x+16/100*y ≤ 3924/10000) :
    y ≤ (213/1000+5*(34657/100000-x))*(1+x) := by
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb),hb]

-- u = cos(angle/3), t = -cos(angle)
theorem tangent {u t : ℝ} (hu : 0 ≤ u) (ht : 4*u^3-3*u = -t) :
    10*u^3*(12*(831/1000)^2-3) ≤ 60*(831/1000)^3 - 30*(831/1000)^2*t := by
  have h : 0 ≤ (u-831/1000)^2*(u+2*(831/1000)) := by positivity
  linarith only [h,ht]

theorem rootLower {t y : ℝ} (hy : 0 ≤ y) (h : y^2+t^2=1) :
    1-t^2/2-t^4/2 ≤ y := by
  have hq : 0 ≤ (1-t^2)*t^4*(3+t^2) := by
    have h1 : 0 ≤ 1-t^2 := by linarith [sq_nonneg y]
    positivity
  by_contra! hn
  linarith only [h,hq,mul_pos (sub_pos.mpr hn) (by linarith : 0 < (1-t^2/2-t^4/2)+y)]

theorem poly {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1+t)*(5513/1000-4131/1000*t+t^2/2+t^4/2) < 566/100 := by
  have bound (n : ℝ) (hn : t ≤ n) :
      t^3+t^4+t^5 ≤ (n+n^2+n^3)*t^2 := by
    have h0 := ht.trans hn
    linarith only [mul_nonneg (sub_nonneg.mpr hn)
      (by positivity : 0 ≤ t^2*(1+n+t+n^2+n*t+t^2))]
  rcases le_total t (1/3) with h|h
  · linarith only [bound _ h, sq_nonneg (3380*t-691),sq_nonneg t]
  rcases le_total t (3/5) with g|g
  · linarith only [bound _ g, mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 3*t-382/1000),
      sq_nonneg t]
  · linarith only [bound _ hu, mul_nonneg (sub_nonneg.mpr g) (by linarith : 0 ≤ 21/10*t-122/1000),
      sq_nonneg t]
theorem checkpoint {u t y r b : ℝ}
    (hu : 0 ≤ u) (ht : 4*u^3-3*u = -t)
    (hy : 0 ≤ y) (h : y^2+t^2=1) (ht1 : t ≤ 1)
    (hr : 0 ≤ r) (hr1 : 2*r ≤ 1+t) (hb : 1/3 ≤ b) (hc : b ≤ r*u^3) :
    0 ≤ t ∧ 10*b-3043/1000 < r*y-213/1000*(1-r*t) := by
  have H := tangent hu ht
  have hz : 0 ≤ t := by
    by_contra! ht0
    have e : 10*u^3 ≤ 652/100-4*t := by linarith only [H,ht0]
    linarith only [hb,hc,mul_le_mul_of_nonneg_left e hr,
      mul_le_mul_of_nonneg_right hr1 (by linarith : 0 ≤ 652/100-4*t),ht0,sq_nonneg t]
  have e : 10*u^3 ≤ 6513/1000-3918/1000*t := by linarith only [H,hz]
  have p : 0 ≤ 5513/1000-4131/1000*t+t^2/2+t^4/2 := by
    linarith only [ht1,sq_nonneg t,sq_nonneg (t^2)]
  refine ⟨hz,?_⟩
  linarith only [hc,mul_le_mul_of_nonneg_left e hr,
    mul_le_mul_of_nonneg_left (rootLower hy h) hr, mul_le_mul_of_nonneg_right hr1 p,
    poly hz ht1]

-- Normalized signed barycentric coefficients l_i times h_i = 1+x_i
-- have sum h. The negative total is at most H.
theorem signedProjection {I : Type} [Fintype I] (v n d : I → ℝ) (h H : ℝ)
    (hh : 0 ≤ h) (hv : ∀ i, 0 ≤ v i) (hn : ∀ i, 0 ≤ n i)
    (hsep : ∀ i, v i = 0 ∨ n i = 0)
    (hd : ∀ i, 0 ≤ d i) (hs : (∑ i,v i)-(∑ i,n i) = h)
    (hN : (∑ i,n i) ≤ H) :
    (∑ i, (v i+n i)*(213/1000+5*d i)) ≤
      213/1000*h + 5*h*(∑ i,d i) + (426/1000+5*(∑ i,d i))*H := by
  -- v_i, n_i are disjoint positive and negative parts (see hsep).
  have hs₁ : (∑ i,v i) ≤ h+H := by linarith only [hs,hN]
  have hs₂ : ∀ i, v i+n i ≤ h+H := by
    intro i
    have h1 : v i ≤ ∑ j,v j :=
      Finset.single_le_sum (f := v) (fun j _ => hv j) (Finset.mem_univ i)
    have h2 : n i ≤ ∑ j,n j :=
      Finset.single_le_sum (f := n) (fun j _ => hn j) (Finset.mem_univ i)
    rcases hsep i with a|a <;> linarith only [a,h1,h2,hN,hs₁,hh]
  have he : (∑ i, (v i+n i)*(213/1000+5*d i)) ≤
      ∑ i, (v i* (213/1000) + n i* (213/1000) + (h+H)*5*d i) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    linarith only [mul_le_mul_of_nonneg_right (hs₂ i) (hd i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.mul_sum] at he
  linarith only [he,hs₁,hN]

theorem outerBudget {D W : ℝ} (hW : 0 ≤ W)
    (h : (3/4-2*(34657/100000))*W ≤ 3971/100000-D) :
    (1+34657/100000)*W ≤ 237/10*(3971/100000-D) := by
  linarith only [h,hW]

theorem collision {D h b H Y : ℝ} (hd : 0 ≤ D) (hh : h ≤ 1)
    (hb : 3*(34657/100000)-D ≤ 3*b)
    (hH : H ≤ 237/10*(3971/100000-D))
    (hp : 10*b-3043/1000 < Y-213/1000*h)
    (hy : Y ≤ 213/1000*h+5*h*D+(426/1000+5*D)*H) :
    False := by
  linarith only [hb,hp,hy,mul_le_mul_of_nonneg_right hH
    (by positivity : 0 ≤ 426/1000+5*D), mul_le_mul_of_nonneg_right hh hd,
    sq_nonneg (118500*D-1480),sq_nonneg D,hd]

theorem noThree {I : Type} [Fintype I] (v n d : I → ℝ)
    {W u t y r b : ℝ}
    (hu : 0 ≤ u) (ht : 4*u^3-3*u = -t)
    (hy : 0 ≤ y) (h : y^2+t^2=1) (ht1 : t ≤ 1)
    (hr : 0 ≤ r) (hr1 : 2*r ≤ 1+t) (hb : 1/3 ≤ b) (hc : b ≤ r*u^3)
    (hv : ∀ i, 0 ≤ v i) (hn : ∀ i, 0 ≤ n i)
    (hsep : ∀ i, v i = 0 ∨ n i = 0) (hd : ∀ i, 0 ≤ d i)
    (hs : (∑ i,v i)-(∑ i,n i) = 1-r*t)
    (he : (∑ i,n i) ≤ (1+34657/100000)*W)
    (hW : 0 ≤ W) (hM : (3/4-2*(34657/100000))*W ≤ 3971/100000-∑ i,d i)
    (hmax : 3*(34657/100000)-(∑ i,d i) ≤ 3*b)
    (hY : r*y ≤ ∑ i, (v i+n i)*(213/1000+5*d i)) :
    False := by
  obtain ⟨hz,hp⟩ := checkpoint hu ht hy h ht1 hr hr1 hb hc
  have hh : 0 ≤ 1-r*t := by
    linarith only [hr1,ht1,mul_le_mul_of_nonneg_left ht1 hr]
  exact collision (Finset.sum_nonneg (fun i _ => hd i))
    (by linarith only [mul_nonneg hr hz] : 1-r*t ≤ 1)
    hmax (outerBudget hW hM) hp
    (hY.trans (signedProjection v n d _ _ hh hv hn hsep hd hs he))

#print axioms direction
#print axioms slope
#print axioms tangent
#print axioms rootLower
#print axioms poly
#print axioms checkpoint
#print axioms signedProjection
#print axioms outerBudget
#print axioms collision
#print axioms noThree
end CapThree
