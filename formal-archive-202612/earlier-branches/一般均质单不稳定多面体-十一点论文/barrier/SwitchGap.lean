import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

/- Quantitative part of the support-switch argument. AI-assisted with OpenAI Codex.
   The hypotheses concern lengths, support values and the elementary extrusion.
   The geometric production of these quantities is in the accompanying note. -/
namespace SwitchGap

noncomputable def δ : ℝ := 1 / 20000000
noncomputable def κ : ℝ := δ ^ 4 / 48
noncomputable def ρ : ℝ := 1 + δ / 8

theorem smallGain {t : ℝ} (ht3 : t ^ 3 ≤ κ) :
    t < δ / 64 ∧ 4*t < (ρ - 1)*(1-t) ∧
    2*(ρ ^ 3-1) < δ * ρ ^ 2 ∧ 2*ρ < 3 := by
  have h : t < δ / 64 := by
    by_contra! hn
    have step := pow_le_pow_left₀ (by unfold δ; norm_num : 0 ≤ δ / 64) hn 3
    have bad := step.trans ht3
    norm_num [κ, δ] at bad
  refine ⟨h, ?_, ?_, ?_⟩
  · unfold ρ
    unfold δ at *
    linarith only [h]
  · norm_num [ρ, δ]
  · norm_num [ρ, δ]

theorem width_bound {r l q : ℝ} (hl : 0 ≤ l) (h : r ^ 2 + l ^ 2 ≤ 1 + 2*q)
    (hq : q ≤ 3*δ) : r ^ 2 * l ^ 3 ≤ 2*(39/50:ℝ)^5/3 := by
  let b : ℝ := 39 / 50
  have hb : 0 < b := by unfold b; norm_num
  have A : r ^ 2 ≤ 5*b^2/3 - l^2 := by
    unfold b
    unfold δ at hq
    linarith only [h, hq]
  have C := mul_le_mul_of_nonneg_right A (pow_nonneg hl 3)
  have I : 2*b^5/3 - (5*b^2/3 - l^2)*l^3 =
      (l-b)^2 * (3*l^3+6*b*l^2+4*b^2*l+2*b^3)/3 := by ring
  have J : 0 ≤ (l-b)^2 * (3*l^3+6*b*l^2+4*b^2*l+2*b^3)/3 := by positivity
  change r^2*l^3 ≤ 2*b^5/3
  linarith only [C, I, J]

theorem arithmetic {r l q G : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hq : δ ≤ q) (hh : r^2+l^2 ≤ 1+2*q)
    (hg : (15/16:ℝ)^2*q^4 ≤ 216*(r^2*l^3)*G) : κ < G := by
  by_contra! h
  have A := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 216*(r^2*l^3))
  have dk : 0 < κ := by norm_num [κ, δ]
  rcases le_total q (3*δ) with H | H
  · have B := width_bound hl hh H
    have C := mul_le_mul_of_nonneg_right B dk.le
    have D := pow_le_pow_left₀ (by norm_num [δ] : 0 ≤ δ) hq 4
    unfold κ δ at *
    linarith only [hg, A, C, D]
  · have B := mul_le_mul (pow_le_pow_left₀ hr hr1 2) (pow_le_pow_left₀ hl hl2 3)
                     (pow_nonneg hl 3) (by norm_num : (0:ℝ) ≤ 1^2)
    have C := mul_le_mul_of_nonneg_right B dk.le
    have D := pow_le_pow_left₀ (by norm_num [δ] : 0 ≤ 3*δ) H 4
    unfold κ δ at *
    linarith only [hg, A, C, D]

/-- The q, r, l and h bounds come from a tied supporting edge.
    a is the largest radius in the cut, b is the outer support,
    n is the inner support in the opposite direction. -/
theorem switchGain {r l a h n b q s G : ℝ}
    (hr : 0 ≤ r) (hra : r ≤ a) (ha : a ≤ 1)
    (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hq : δ ≤ q) (hh : r^2 + l^2 ≤ 1 + 2*q)
    (hpr : q^2 ≤ (r^2 - h^2)*l^2)
    (hh0 : h ≤ r) (hn : n ≤ 1) (hw : 0 < h+n)
    (hb : a - δ^2/128 ≤ b)
    (hs : 3*s*(b+n) = 2*(b-h)) (he : s^2*l ≤ 6*G) : κ < G := by
  have hd : 0 < δ := by norm_num [δ]
  have hrd : r ≤ 1 := hra.trans ha
  have hgap : 0 ≤ a-h := by linarith only [hh0,hra]
  have A : r^2-h^2 ≤ 2*r*(a-h) := by
    nlinarith only [sq_nonneg (r-h),mul_nonneg hr (sub_nonneg.mpr hra)]
  have B : q^2 ≤ 2*r*(a-h)*l^2 :=
    hpr.trans (mul_le_mul_of_nonneg_right A (sq_nonneg l))
  have C : r*l^2 ≤ 4 := by
    have hv := mul_le_mul hrd (pow_le_pow_left₀ hl hl2 2) (sq_nonneg l)
        (by norm_num : (0:ℝ) ≤ 1)
    norm_num at hv
    exact hv
  have D := mul_le_mul_of_nonneg_right C hgap
  have E : δ^2 ≤ 8*(a-h) := by
    linarith only [pow_le_pow_left₀ hd.le hq 2,B,D]
  have F : 0 < b-h := by linarith only [hb,E,pow_pos hd 2]
  have Bn : 0 < b+n := by linarith only [F,hw]
  have Z : (15/16:ℝ)*(a-h) ≤ 3*s := by
    apply le_of_mul_le_mul_right _ Bn
    have X := mul_nonneg (sub_nonneg.mpr hb) hw.le
    have Y := mul_nonneg (show 0 ≤ 2 - (a-δ^2/128+n) by
      linarith only [ha, hn, sq_nonneg δ]) F.le
    have W := mul_nonneg (show 0 ≤ a-δ^2/128-h-(15/16)*(a-h) by
      linarith only [E]) Bn.le
    linarith only [hs, X, Y, W]
  have P : (15/16:ℝ)*q^2 ≤ 6*r*s*l^2 := by
    linarith only [B, mul_le_mul_of_nonneg_left Z
      (show 0 ≤ r*l^2 by positivity)]
  have Q := pow_le_pow_left₀ (by positivity : 0 ≤ (15/16:ℝ)*q^2) P 2
  apply arithmetic hr hrd hl hl2 hq hh
  linarith only [Q, mul_le_mul_of_nonneg_left he (show 0 ≤ r^2*l^3 by positivity)]
open scoped InnerProductSpace

/-- A common unit supporting normal, an actual crossing arrow gap and the
    width and volume inequalities for the extruded segment imply the gain. -/
theorem fromEdge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u : E) (a n b s G : ℝ)
    (hu : ‖u‖ = 1) (htie : ⟪x,u⟫_ℝ = ⟪y,u⟫_ℝ)
    (hx : ‖x‖ ≤ a) (ha : a ≤ 1) (hy : ‖y‖ ≤ 1)
    (hq : δ ≤ ⟪x, x-y⟫_ℝ)
    (hn : n ≤ 1) (hw : 0 < ⟪x,u⟫_ℝ+n)
    (hb : a - δ^2/128 ≤ b)
    (hs : 3*s*(b+n) = 2*(b-⟪x,u⟫_ℝ)) (he : s^2*‖x-y‖ ≤ 6*G) : κ < G := by
  have heq : ⟪x,x-y⟫_ℝ = ‖x‖^2 - ⟪x,y⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hc : ⟪x,u⟫_ℝ ≤ ‖x‖ := by simpa only [hu,mul_one] using real_inner_le_norm x u
  have hc2 : ‖x‖^2 + ‖x-y‖^2 ≤ 1 + 2*⟪x,x-y⟫_ℝ := by
    rw [norm_sub_sq_real, heq]
    linarith only [pow_le_pow_left₀ (norm_nonneg y) hy 2]
  have hc3 : ‖x-y‖ ≤ 2 := by linarith only [hx, ha, hy, norm_sub_le x y]
  let h := ⟪x,u⟫_ℝ
  have hz : ⟪u,x-y⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_comm x u, real_inner_comm y u, htie, sub_self]
  have hq' : ⟪x,x-y⟫_ℝ ≤ ‖x-h • u‖ * ‖x-y‖ := by
    have cauchy := real_inner_le_norm (x-h • u) (x-y)
    rwa [inner_sub_left, real_inner_smul_left, hz, mul_zero, sub_zero] at cauchy
  have hp : ‖x-h • u‖^2 = ‖x‖^2 - h^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, mul_one,
        Real.norm_eq_abs, sq_abs]
    unfold h
    ring
  have hsquare := pow_le_pow_left₀ (le_trans (by norm_num [δ] : 0 ≤ δ) hq) hq' 2
  rw [mul_pow,hp] at hsquare
  exact switchGain (norm_nonneg _) hx ha (norm_nonneg _) hc3 hq hc2 hsquare hc hn hw hb hs he

#check fromEdge
end SwitchGap
#print axioms SwitchGap.smallGain
#print axioms SwitchGap.width_bound
#print axioms SwitchGap.arithmetic
#print axioms SwitchGap.switchGain
#print axioms SwitchGap.fromEdge
