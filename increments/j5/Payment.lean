import Cross
import MixedAngle

/-! Assembly of the scalar estimates in the joint U117 calculation.
All entries are actual inputs, with the same a,b,r,U and marks on both sides.
The existence of these arrays from arbitrary matrix data is a separate step. -/
noncomputable section
open scoped Real
namespace Qutrit.U117

theorem frobenius_bound {p q a b r Re Im Re' Im' : ℝ}
    (h : (p+q)^2 + (a+b+r)^2 + 2*((Re+Re')^2+(Im+Im')^2) ≤ 4) :
    p*q + a*b + 2*(Re*Re'+Im*Im') ≤ D a b r := by
  unfold D
  linarith [sq_nonneg (p-q),sq_nonneg (Re-Re'),sq_nonneg (Im-Im')]

theorem cross_scalar {a b r U c g k l m X Y Z R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hab : b ≤ a)
    (hs : a+b+r ≤ 2) (hu : U^2 = 4-(a+b+r)^2)
    (hl : l ≤ 1) (hm : m ≤ 1) (hm0 : 0 ≤ m)
    (hc : c^2 ≤ 1) (hgeo : l*m ≤ (c+√(1-l)*√(1-m))^2)
    (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hx : X ≤ D a b r) (hy : Y ≤ (U+b)*g) (hz : Z ≤ (U+a)*k)
    (hR : R^2 ≤ (1-theta a b*c^2)*X + gamma a b*(Y+Z)) :
    R^2 ≤ (1-r*a*l+g)*(1-r*b*m+k) := by
  have hd : 0 ≤ D a b r := by
    have he : D a b r = U^2/4 + a*b := by unfold D; linarith
    rw [he]; positivity
  obtain ⟨ht,ht',hγ,_⟩ := angle_parameters ha hb hr.le hs
  have h0 : 0 ≤ 1-theta a b*c^2 := by nlinarith
  have hpay := angle_bound ha hb hr hd hl hm hm0 hgeo
  have hrow := row_bound ha hb hs hu
  have hrow' : gamma a b * (U+b) ≤ 1-r*b := by
    linarith only [hrow, mul_le_mul_of_nonneg_left hab hγ.le,
      mul_le_mul_of_nonneg_left hab hr.le]
  have h1 := mul_le_mul_of_nonneg_right hrow.le hk
  have h2 := mul_le_mul_of_nonneg_right hrow' hg
  have h3 := mul_le_mul_of_nonneg_left hl (mul_nonneg (mul_pos hr ha).le hk)
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_pos hr hb).le hg)
  linarith only [hR,hpay,h1,h2,h3,h4,mul_nonneg hg hk,mul_le_mul_of_nonneg_left hx h0,
    mul_le_mul_of_nonneg_left (add_le_add hy hz) hγ.le]

theorem array_budget {ι : Type} [Fintype ι]
    (x y u v t : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ht : ∀ i, (t i)^2 ≤ u i*v i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    {T G L c H : ℝ} (hT : 0 < T) (hg : 0 < G) (hg' : G ≤ 1/2)
    (hl : 1/2 ≤ L) (he : L = 1-T*c^2) (htg : 3*G = 2*T*(1+G))
    (hj : 0 ≤ 1-∑ i, u i) (hh : 3*c^2/4 ≤ H) (hh' : H ≤ 1)
    (hb : (∑ i, (x i+y i)*u i) = 2*(H-(1-∑ i, u i)))
    (hq : (∑ i, (x i*y i)*u i) ≤ H^2) :
    (∑ i, t i)^2 ≤ L*(∑ i, v i) + G*((∑ i, x i*v i)+(∑ i, y i*v i)) := by
  have hsum := weighted_sum x y u hu hx hy hT hg hg' hl he htg hj hh hh' hb hq
  have hd (i : ι) : 0 < L+G*(x i+y i) := add_pos_of_pos_of_nonneg (by linarith)
    (mul_nonneg hg.le (add_nonneg (hx i).1 (hy i).1))
  have h := weighted_squares _ u v t hd hu hv ht hsum
  simpa only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] using h

#print axioms frobenius_bound
#print axioms cross_scalar
#print axioms array_budget
end Qutrit.U117

namespace Qutrit.U117
open scoped Real

/-- Finite-array form of the common cross estimate. X and Y entries are
represented by squared magnitudes v and u and their real cross products t.
Local matrix realization of the listed inequalities is still required. -/
theorem common_cross {ι : Type} [Fintype ι]
    (x y u v t : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ht : ∀ i, (t i)^2 ≤ u i*v i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    {a b r U c g k l m H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hab : b ≤ a) (hs : a+b+r ≤ 2) (hU : U^2 = 4-(a+b+r)^2)
    (hl : l ≤ 1) (hm : m ≤ 1) (hm0 : 0 ≤ m)
    (hc : c^2 ≤ 1) (hgeo : l*m ≤ (c+√(1-l)*√(1-m))^2)
    (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hj : 0 ≤ 1-∑ i, u i) (hh : 3*c^2/4 ≤ H) (hh' : H ≤ 1)
    (hB : (∑ i, (x i+y i)*u i) = 2*(H-(1-∑ i, u i)))
    (hQ : (∑ i, (x i*y i)*u i) ≤ H^2)
    (hX : (∑ i, v i) ≤ D a b r)
    (hY : (∑ i, x i*v i) ≤ (U+b)*g) (hZ : (∑ i, y i*v i) ≤ (U+a)*k) :
    (∑ i, t i)^2 ≤ (1-r*a*l+g)*(1-r*b*m+k) := by
  obtain ⟨hT,hT',hG,hG',htg⟩ := angle_parameters ha hb hr.le hs
  have hL : 1/2 ≤ 1-theta a b*c^2 := by nlinarith
  exact cross_scalar ha hb hr hab hs hU hl hm hm0 hc hgeo hg hk hX hY hZ
    (array_budget x y u v t hu hv ht hx hy hT hG hG' hL rfl htg hj hh hh' hB hQ)

#print axioms common_cross
end Qutrit.U117
