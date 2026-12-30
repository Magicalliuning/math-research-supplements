import RowWindow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Consume individual two-row pieces with the same weak-row parameters.
This file isolates the remaining operator estimates rather than assuming
a price bound. Compare the truncation and two-row comparisons of Li and
Wang, supplementary (D), analytic note c5aad4aa. -/
noncomputable section
open scoped BigOperators
namespace Qutrit.RowWindow

/-- The scalars encode an ordinary positive part of trace g and a
sum of transposed pure terms of weights p with Schmidt coefficients x,y.
Only the indicated bounds on the two separate projections, the cross
term and the loss of the bottom vector are used. -/
structure Data (ι : Type*) [Fintype ι] (m H : ℝ) where
  a : ℝ
  b : ℝ
  w : ℝ
  z : ℝ
  g : ℝ
  p : ι → ℝ
  x : ι → ℝ
  y : ι → ℝ
  b0 : 0 ≤ b
  ba : b ≤ a
  a1 : a ≤ 1
  w0 : 0 ≤ w
  w1 : w ≤ 1
  g0 : 0 ≤ g
  p0 : ∀ i, 0 ≤ p i
  unit : ∀ i, x i ^ 2 + y i ^ 2 = 1
  mass : g + ∑ i, p i = 1-w
  cross : z^2 ≤ w*(1-w)*variance a b
  upper : H ≤ g + (∑ i, p i*((1-b)*(x i)^2+(1-a)*x i*y i)) + a*w + 2*z
  lower : m ≤ (∑ i, p i*(x i*y i)) + ((1-2*m)/m)*w

theorem price {ι : Type*} [Fintype ι] {m H t : ℝ} (D : Data ι m H)
    (ht : 3/4 ≤ t) (ht' : t ≤ 1) (hm : t/(1+t^2) ≤ m) :
    A t * H + B t * m ≤ 1 := by
  let R := reserve t D.a D.b
  have h := pays ht ht' hm D.b0 D.ba D.a1
  have hA : 0 ≤ A t := by unfold A; nlinarith
  have hB : 0 ≤ B t := by unfold B; nlinarith
  let f := fun i => (1-D.b)*(D.x i)^2 + (1-D.a)*D.x i*D.y i
  let q := fun i => D.x i*D.y i
  have hs (i : ι) : A t * f i + B t * q i ≤ 1-R := by
    have htst := h.plane (D.x i) (D.y i)
    rw [D.unit i, mul_one] at htst
    change _ ≤ 1-reserve t D.a D.b
    dsimp only [f,q]
    unfold B
    have he : t^2 + 2*t - 1 = 2*t - A t := by unfold A; ring
    rw [he]
    linear_combination htst
  have hsum : A t * (∑ i, D.p i*f i) + B t * (∑ i, D.p i*q i) ≤
      (1-R) * (∑ i, D.p i) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linear_combination mul_le_mul_of_nonneg_left (hs i) (D.p0 i)
  have h₀ : A t * D.g ≤ (1-R) * D.g :=
    mul_le_mul_of_nonneg_right h.cap D.g0
  have hstrong : A t * (D.g+∑ i, D.p i*f i) + B t * (∑ i, D.p i*q i) ≤ (1-R)*(1-D.w) := by
    rw [← D.mass]
    linear_combination hsum + h₀
  have hu : H ≤ D.g + (∑ i, D.p i*f i) + D.a*D.w + 2*D.z := D.upper
  have hl : m ≤ (∑ i, D.p i*q i) + ((1-2*m)/m)*D.w := D.lower
  have htotal : (1-R)*(1-D.w)+(A t*D.a+loss t m)*D.w+2*A t*D.z ≤ 1 :=
    absorb h (by linarith) ht' D.w0 D.w1 D.cross
  rw [loss,mul_div_assoc] at htotal
  linear_combination mul_le_mul_of_nonneg_left hu hA +
    mul_le_mul_of_nonneg_left hl hB + hstrong + htotal

/-- Exact price maximizer for a violating pair. There is no extremum
over matrices in this scalar selection step. -/
theorem select_slope {m H : ℝ} (hp : 0 < m) (hm : m ≤ 1/2)
    (hd : 1/2 < H-m) (hbad : (H-m)*(1-(H-m)) < m^2) :
    let t := m/(H-m)
    0 < t ∧ t < 1 ∧ t/(1+t^2) < m ∧ 1 < A t * H + B t * m ∧
    ∀ r : ℝ, A r * H + B r * m ≤ A t * H + B t * m := by
  intro t
  let d := H-m
  have h0 : 0 < d := by unfold d; linarith
  have he : d*t = m := mul_div_cancel₀ _ h0.ne'
  have h1 : H = d+m := by unfold d; ring
  have hf : 1 < d*(1+t^2) := by
    apply lt_of_mul_lt_mul_left _ h0.le
    change d*(1-d) < m^2 at hbad
    linear_combination hbad - (d*t+m)*he
  have hpos : 0 < t := div_pos hp h0
  have hlt : t < 1 := (div_lt_one h0).mpr (by unfold d;linarith)
  have htm : t/(1+t^2) < m := by
    apply (div_lt_iff₀ (by positivity : 0 < 1+t^2)).mpr
    rw [← he]
    linear_combination mul_lt_mul_of_pos_left hf hpos
  have val (r : ℝ) : A r * H+B r*m = d*(1+t^2) - d*(r-t)^2 := by
    unfold A B
    rw [h1,← he]
    ring
  refine ⟨hpos,hlt,htm,?_,?_⟩
  · simpa only [val,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using hf
  · intro r
    rw [val,val]
    nlinarith only [mul_nonneg h0.le (sq_nonneg (r-t))]

theorem below_three_quarters {ι : Type*} [Fintype ι] {m H : ℝ} (D : Data ι m H)
    (hp : 0 < m) (hm : m ≤ 1/2) (hd : 1/2 < H-m) (hbad : (H-m)*(1-(H-m)) < m^2) :
    m/(H-m) < 3/4 := by
  obtain ⟨_,h₁,hm',hbad',_⟩ := select_slope hp hm hd hbad
  exact lt_of_not_ge fun h => hbad'.not_ge (price D h h₁.le hm'.le)

#print axioms price
#print axioms select_slope
#print axioms below_three_quarters
end Qutrit.RowWindow
