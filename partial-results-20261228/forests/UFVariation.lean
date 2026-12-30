import Mathlib

/-! Algebraic restrictions used in two-variable variation of the four forest
counts. Lower and upper boundary inequalities have to be justified separately
when applying the statements. -/
namespace ForestStep.Variation

def factor (a b c x y : ℝ) := a*x + (b + c*x)*y

def excess (a b c d e f L : ℝ) (m : ℝ → ℝ → ℝ) (x y : ℝ) :=
  factor a b c x y * factor d e f x y - L*x*y*m x y

theorem excess_identity (z₀ z₁ z₂ z₃ x y a b c d e f L : ℝ)
    (ha : z₀ - z₁ = factor a b c x y)
    (hb : z₀ - z₂ = factor d e f x y)
    (hL : z₀ + z₃ - z₁ - z₂ = L*x*y) :
    z₁*z₂ - z₀*z₃ = excess a b c d e f L (fun _ _ => z₀) x y := by
  unfold excess
  rw [← ha, ← hb, ← hL]
  ring

/-- If a mixed coefficient vanished or were negative, either deletion
or the homogeneous coefficient for contraction would fail strictness. -/
theorem strict_mixed (a b c d e f L w : ℝ) (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (hm : ∀ y : ℝ, 0 ≤ y → 0 < m (-w) y)
    (hdelete : ∀ y : ℝ, 0 ≤ y → 0 < excess a b c d e f L m (-w) y)
    (hs : ∀ x : ℝ, -w ≤ x → x ≤ 0 → 0 ≤ s x)
    (hcontract : ∀ x : ℝ, -w ≤ x → x ≤ 0 →
      0 < (b+c*x)*(e+f*x) - L*x*s x) :
    0 < L := by
  by_contra! hL
  have h : 0 < b+c*(-w) := by
    by_contra! hn
    have hcw : b ≤ c*w := by linarith
    have hc : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le hb hcw) hw.le
    have hx : -w ≤ -(b/c) := by
      rw [neg_le_neg_iff, div_le_iff₀ hc]
      rw [mul_comm]
      exact hcw
    have hxc : -(b/c) ≤ 0 := neg_nonpos.mpr (div_nonneg hb.le hc.le)
    have hbad := hcontract (-(b/c)) hx hxc
    have hp := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hL hxc) (hs _ hx hxc)
    have hz : b+c*(-(b/c)) = 0 := by field_simp; ring
    rw [hz] at hbad
    linarith only [hp,hbad]
  let y := a*w / (b+c*(-w))
  have hy : 0 < y := div_pos (mul_pos ha hw) h
  have hz : factor a b c (-w) y = 0 := by
    unfold factor y
    rw [mul_div_cancel₀ _ h.ne']
    ring
  have hpos := hdelete y hy.le
  rw [excess, hz,zero_mul,zero_sub] at hpos
  have hprod : 0 < w*y*m (-w) y := mul_pos (mul_pos hw hy) (hm y hy.le)
  have : 0 < L * (w*y*m (-w) y) := by linarith only [hpos]
  exact (not_lt_of_ge hL) (pos_of_mul_pos_left this hprod.le)

/-- An arbitrarily large positive linking activity can test the linear
coefficient after a vertex split. -/
theorem split_linear (k₀ k₁ k₂ k₃ : ℝ)
    (h : ∀ t : ℝ, 0 < t → (t+k₀)*(t+k₃) ≤ (t+k₁)*(t+k₂)) :
    k₀ + k₃ - k₁ - k₂ ≤ 0 := by
  by_contra! hn
  let D := k₀+k₃-k₁-k₂
  let E := k₁*k₂-k₀*k₃
  have hd : 0 < D := hn
  let t := (|E|+1)/D
  have ht : 0 < t := div_pos (by positivity) hd
  have hg : t*D ≤ E := by unfold D E; linarith only [h t ht]
  rw [show t * D = |E|+1 from div_mul_cancel₀ _ hd.ne'] at hg
  linarith only [hg,le_abs_self E]

/-- No calculus is needed at the interior point of one edge. -/
theorem stationary (b c w : ℝ) (hw : 0 < w)
    (h : ∀ x : ℝ, -w ≤ x → 0 ≤ b*x + c*x^2) :
    b = 0 := by
  have hi : 0 < |c| + 1 := by positivity
  let t := min w (|b| / (|c|+1))
  by_contra hne
  have ht : 0 < t := lt_min hw (div_pos (abs_pos.mpr hne) hi)
  have hw' : t ≤ w := min_le_left _ _
  have hbd : t*(|c|+1) ≤ |b| := (le_div_iff₀ hi).mp (min_le_right _ _)
  have hcb : c*t < |b| := by
    nlinarith only [hbd, mul_le_mul_of_nonneg_right (le_abs_self c) ht.le, ht]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg] at hcb
    have ht' := h t (by linarith)
    nlinarith only [ht', mul_lt_mul_of_pos_right hcb ht]
  · rw [abs_of_pos hpos] at hcb
    have ht' := h (-t) (neg_le_neg hw')
    nlinarith only [ht', mul_lt_mul_of_pos_right hcb ht]

theorem first_variation (q₀ q₁ q₂ q₃ w : ℝ) (hw : 0 < w)
    (hm : ∀ x : ℝ, -w ≤ x →
      (1+q₀*x)*(1+q₃*x) ≤ (1+q₁*x)*(1+q₂*x)) :
    q₀+q₃-q₁-q₂ = 0 := by
  have hz := stationary (q₁+q₂-q₀-q₃) (q₁*q₂-q₀*q₃) w hw (by
    intro x hx
    linarith only [hm x hx])
  linarith

theorem single_drop (q₀ q₁ q₂ q₃ w : ℝ)
    (hs : q₀+q₃-q₁-q₂ = 0)
    (hd : (1-q₀*w)*(1-q₃*w) < (1-q₁*w)*(1-q₂*w)) :
    0 < (q₀-q₁)*(q₀-q₂) := by
  have he : q₃ = q₁+q₂-q₀ := by linarith
  rw [he] at hd
  apply pos_of_mul_pos_left _ (sq_nonneg w)
  linarith only [hd]

theorem split_nonneg (p q N k₀ k₁ k₂ k₃ : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hcalc : k₀+k₃-k₁-k₂ = -2*p*q*N)
    (h : ∀ t : ℝ, 0 < t → (t+k₀)*(t+k₃) ≤ (t+k₁)*(t+k₂)) :
    0 ≤ N := by
  have h1 := split_linear k₀ k₁ k₂ k₃ h
  have h2 : 0 ≤ N * (2*p*q) := by linarith only [h1,hcalc]
  exact nonneg_of_mul_nonneg_left h2 (by positivity)

theorem corner_obstruction (t N P : ℝ) (ht : 0 < t) (hn : 0 ≤ N)
    (he : t = P - 2*N) : 0 < P := by
  linarith

theorem no_shared_neighbor (s t ap bp aq bq q₀ q₁ q₂ q₃ : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ ap/s - aq/t)
    (hb : 0 ≤ bp/s - bq/t)
    (h₁ : ap + bp = s*(1-q₁))
    (h₃ : aq + bq = t*(1-q₃))
    (hstat : q₀ + q₃ - q₁ - q₂ = 0)
    (hd : q₂ < q₀) : False := by
  have hsum : 0 ≤ (ap + bp)/s - (aq + bq)/t := by
    rw [add_div,add_div]
    linarith
  rw [h₁,h₃,mul_div_cancel_left₀ _ hs.ne',mul_div_cancel_left₀ _ ht.ne'] at hsum
  linarith

end ForestStep.Variation
