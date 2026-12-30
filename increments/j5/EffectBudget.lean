import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Allocations for Li–Wang U126-all-effect (notes d8246cec and 29b5fea3).
The endpoint β = 1 is included in the same formulas. -/
noncomputable section
namespace Qutrit.U126
def alpha (b : ℝ) := 2-b^2
def t (b : ℝ) := b/2
def c (b : ℝ) := alpha b - t b
def G (b : ℝ) := alpha b - b
def L (b p : ℝ) := b+2*(1-b)*p
def e (b p q : ℝ) := t b * L b q / L b p
def A (b p : ℝ) := G b*p/L b p
def M (b p : ℝ) := 1+alpha b + G b*((1-p)/L b p)
def ell (b p : ℝ) := max 1 (2*c b/M b p)
def pay (b p q : ℝ) := c b*ell b q/ell b p
def B (b p q : ℝ) := p*(pay b p q-e b p q)
def F (b p q : ℝ) := A b p + e b p q*q

variable {b p q s : ℝ}
structure Range (b : ℝ) : Prop where
  pos : 0 < b
  top : b ≤ 1

theorem Range.alpha_le (h : Range b) : 1 ≤ alpha b := by
  unfold alpha; nlinarith [h.pos,h.top]
theorem Range.G_nn (h : Range b) : 0 ≤ G b := sub_nonneg.mpr (h.top.trans h.alpha_le)
theorem Range.t_pos (h : Range b) : 0 < t b := half_pos h.pos
theorem Range.c_pos (h : Range b) : 0 < c b := by unfold c t; linarith [h.top,h.alpha_le]
theorem Range.L_pos (h : Range b) (hp : 0 ≤ p) : 0 < L b p :=
  add_pos_of_pos_of_nonneg h.pos (mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr h.top)) hp)

theorem Range.M_min (h : Range b) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 ≤ M b p ∧ c b < M b p := by
  have hn := mul_nonneg h.G_nn (div_nonneg (sub_nonneg.mpr hp') (h.L_pos hp).le)
  unfold M c
  constructor <;> linarith [h.alpha_le,h.t_pos]

theorem Range.M_tangent (h : Range b) (hp : 0 ≤ p) :
    1/2 - (2-b)*(p-1/2) ≤ (1-p)/L b p := by
  rw [le_div_iff₀ (h.L_pos hp)]
  have hpp := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.top)
    (show 0 ≤ 2-b by linarith [h.top])) (sq_nonneg (p-1/2))
  unfold L; linarith

theorem Range.M_pair (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q ≤ 1) :
    4*c b ≤ M b p + M b q := by
  have h1 : 1 ≤ (1-p)/L b p + (1-q)/L b q := by
    linarith [h.M_tangent hp,h.M_tangent hq,mul_nonneg
      (show 0 ≤ 2-b by linarith [h.top]) (sub_nonneg.mpr hpq)]
  have hh := mul_le_mul_of_nonneg_left h1 h.G_nn
  have he : 4*c b ≤ 2+2*alpha b+G b := by unfold c t G alpha; nlinarith [h.pos]
  unfold M; linarith

theorem ell_ge (b p : ℝ) : 1 ≤ ell b p := le_max_left _ _
theorem ell_pos (b p : ℝ) : 0 < ell b p := zero_lt_one.trans_le (ell_ge ..)

theorem Range.small_ell (h : Range b) (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 2*c b ≤ M b p) :
    ell b p = 1 := by
  have hpos := h.c_pos.trans (h.M_min hp hp').2
  rw [ell,max_eq_left ((div_le_one hpos).mpr hm)]

theorem Range.pay_sum (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (h1 : p+q+s=1) : pay b p q + pay b p s ≤ M b p := by
  have hp' : p ≤ 1 := by linarith
  have hq' : q ≤ 1 := by linarith
  have hs' : s ≤ 1 := by linarith
  have hmq := h.M_pair hp hq (by linarith)
  have hms := h.M_pair hp hs (by linarith)
  have hqs := h.M_pair hq hs (by linarith)
  have hc := h.c_pos
  have hmp := h.M_min hp hp'
  have he (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
      (hpair : 4*c b ≤ M b p + M b v) :
      c b*ell b v + c b ≤ M b p ∨ ell b v = 1 := by
    rcases le_total (2*c b) (M b v) with hh|hh
    · exact Or.inr (h.small_ell hv hv' hh)
    have hm := (h.M_min hv hv').2
    have hpos := hc.trans hm
    left
    rw [ell,max_eq_right ((one_le_div hpos).mpr hh),← mul_div_assoc,← le_sub_iff_add_le,
      div_le_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_left hpair hpos.le,
      mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hh)]
  unfold pay
  rw [← add_div,div_le_iff₀ (ell_pos ..)]
  rcases le_total (2*c b) (M b p) with hsmall|hlarge
  · rw [h.small_ell hp hp' hsmall,mul_one]
    rcases le_total (2*c b) (M b q) with hq2|hq2
    · rw [h.small_ell hq hq' hq2,mul_one]
      rcases he s hs hs' hms with hs2|hs2
      · linarith
      · rw [hs2]; linarith
    · rw [h.small_ell hs hs' (by linarith),mul_one]
      rcases he q hq hq' hmq with hq3|hq3
      · exact hq3
      · rw [hq3]; linarith
  · rw [h.small_ell hq hq' (by linarith),h.small_ell hs hs' (by linarith),mul_one]
    have hpos := hc.trans hmp.2
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (2*c b/M b p)) hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at h2
    unfold ell
    linarith

#print axioms Range.pay_sum
end Qutrit.U126

namespace Qutrit.U126
variable {b p q s : ℝ}

theorem Range.e_pos (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 < e b p q := div_pos (mul_pos h.t_pos (h.L_pos hq)) (h.L_pos hp)

theorem Range.e_bound (h : Range b) (hp : 0 ≤ p) (hq : q ≤ 1) :
    e b p q ≤ 1-t b := by
  have h1 : L b q ≤ 2-b := by
    unfold L
    linarith [mul_nonneg (sub_nonneg.mpr h.top) (sub_nonneg.mpr hq)]
  have h2 : b ≤ L b p := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.top)) hp)
  rw [e,div_le_iff₀ (h.L_pos hp)]
  have hl := mul_le_mul_of_nonneg_left h1 h.t_pos.le
  have hr := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-t b by unfold t; linarith [h.top])
  unfold t at *
  linarith

theorem Range.pay_bound (h : Range b) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : q ≤ 1) :
    e b p q ≤ pay b p q := by
  apply (h.e_bound hp hq).trans
  rw [pay,le_div_iff₀ (ell_pos ..)]
  have hm := h.M_min hp hp'
  have hpos := h.c_pos.trans hm.2
  have hq' := mul_le_mul_of_nonneg_left (ell_ge b q) h.c_pos.le
  rcases max_choice (1 : ℝ) (2*c b/M b p) with he|he
  · rw [show ell b p = _ from he]
    unfold c at *
    linarith [h.alpha_le]
  · rw [show ell b p = _ from he,← mul_div_assoc,div_le_iff₀ hpos]
    have ht := h.t_pos
    linarith only [mul_le_mul_of_nonneg_right hq' hpos.le,
      mul_le_mul_of_nonneg_left hm.1 h.c_pos.le, mul_pos ht h.c_pos]

theorem Range.A_nn (h : Range b) (hp : 0 ≤ p) : 0 ≤ A b p :=
  div_nonneg (mul_nonneg h.G_nn hp) (h.L_pos hp).le

theorem Range.B_nn (h : Range b) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : q ≤ 1) :
    0 ≤ B b p q := mul_nonneg hp (sub_nonneg.mpr (h.pay_bound hp hp' hq))

theorem Range.e_sum (h : Range b) (hp : 0 ≤ p) (h1 : p+q+s=1) :
    e b p q + e b p s = 1 - A b p := by
  have hh := h.L_pos hp
  unfold e A
  field_simp
  rw [show s = 1-p-q by linarith]
  unfold t L G alpha
  ring

theorem Range.B_sum (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (h1 : p+q+s=1) :
    B b p q + B b p s ≤ alpha b*p + A b p := by
  have he : p*(M b p-(1-A b p)) = alpha b*p+A b p := by
    have hh := h.L_pos hp
    unfold M A
    field_simp
    ring
  unfold B
  rw [← mul_add,sub_add_sub_comm,h.e_sum hp h1,← he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h.pay_sum hp hq hs h1) le_rfl) hp

theorem Range.e_prod (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    e b p q * e b q p = t b ^ 2 := by
  have hl := h.L_pos hp
  have hk := h.L_pos hq
  unfold e
  field_simp

theorem pay_prod (b p q : ℝ) : pay b p q * pay b q p = c b ^ 2 := by
  have hl := ell_pos b p
  have hk := ell_pos b q
  unfold pay
  field_simp

theorem Range.F_prod (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q ≤ 1) :
    (c b)^2*p*q ≤ F b p q * F b q p := by
  have hl := h.L_pos hp
  have hk := h.L_pos hq
  have hs : L b p + L b q ≤ 2 := by
    unfold L; linarith [mul_nonneg (sub_nonneg.mpr h.top) (sub_nonneg.mpr hpq)]
  have he : L b p * L b q ≤ 1 := by nlinarith [sq_nonneg (L b p - L b q)]
  have hsq : 2*p*q*(L b p*L b q) ≤ p^2*L b p + q^2*L b q := by
    have hpp : p^2*L b p+q^2*L b q ≥ 0 := by positivity
    apply le_of_sq_le_sq _ hpp
    have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*p^2*q^2*(L b p*L b q) by positivity)
    linarith only [h1,sq_nonneg (p^2*L b p - q^2*L b q)]
  have h3 : c b = G b+t b := by unfold c G t; ring
  have h4 : F b p q * F b q p * (L b p * L b q) =
      t b^2*p*q*(L b p*L b q) + G b^2*p*q + G b*t b*(p^2*L b p+q^2*L b q) := by
    unfold F A e
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (mul_pos hl hk)
  rw [h4,h3]
  linarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg h.G_nn h.t_pos.le),
    mul_le_mul_of_nonneg_left he (show 0 ≤ G b^2*p*q by positivity)]

#print axioms Range.B_sum
#print axioms Range.F_prod
end Qutrit.U126
