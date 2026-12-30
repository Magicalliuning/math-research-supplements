import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Convex-Layer Cancellation, Bernstein Slope Certificates, Cut Joining, and Width Bounds

Formalizes Sections "Moment certificates" and "Width estimates for a predecessor" of `0thomas-2`:
1. Cancellation identity `∫_0^B x(1 - x/B)² dx = ∫_0^{B/3} t(1 + t/B)² dt = B²/12` and
   short-extent strict positivity & monotonicity in `B`.
2. Cubic/quartic/quadratic Bernstein basis positivity, exact 5-coefficient quartic Bernstein
   expansion of `12 ∫_l^x t L(t)² dt`, and slope-certificate soundness (`G(r) ≥ ρ D(r)` on
   `[l, r₀]` from finite rational coefficient checks).
3. Atom quadratic Bernstein test and monotonicity of `(1 + f)(W - 2f) / (d - f)²` on `[a, d)`.
4. Cut-joining lemma (`g + j < 0, g ≤ u, j ≤ v, u + v ≥ 0 ⇒ ∃ h ∈ [-12, 12], ...`).
5. Equal-level width bound (9)–(10) with exact constant `8/81`.
6. Abstract layer-integral linear contradiction theorem (zero first moment impossibility).
7. Predecessor-of-junction dominance bounds for `h = 5` (`S₁(R)`), `h = 6`, and `h = 7` (`S₂(R)`).
-/

noncomputable section
namespace Lean13.LayerCert

open Real Set MeasureTheory intervalIntegral

/-! ### 1. Cancellation Identity & Short-Extent Surplus -/

/-- Positive-side cancellation integral: `∫_0^B x (1 - x/B)² dx = B² / 12`. -/
theorem cancel_pos_integral {B : ℝ} (hB : B ≠ 0) :
    ∫ x in (0 : ℝ)..B, x * (1 - x / B) ^ 2 = B ^ 2 / 12 := by
  let P : ℝ → ℝ := fun x => x ^ 2 / 2 - 2 * x ^ 3 / (3 * B) + x ^ 4 / (4 * B ^ 2)
  have hd : ∀ x ∈ uIcc 0 B, HasDerivAt P (x * (1 - x / B) ^ 2) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hx2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      have hr := hx.mul hx
      rw [show (fun t : ℝ => t ^ 2) = fun t => t * t by funext t; ring,
          show 2 * x = 1 * x + x * 1 by ring]; exact hr
    have hx3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      have hr := hx2.mul hx
      rw [show (fun t : ℝ => t ^ 3) = fun t => t ^ 2 * t by funext t; ring,
          show 3 * x ^ 2 = 2 * x * x + x ^ 2 * 1 by ring]; exact hr
    have hx4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
      have hr := hx3.mul hx
      rw [show (fun t : ℝ => t ^ 4) = fun t => t ^ 3 * t by funext t; ring,
          show 4 * x ^ 3 = 3 * x ^ 2 * x + x ^ 3 * 1 by ring]; exact hr
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      rw [show (fun t : ℝ => t ^ 2 / 2) = fun t => t ^ 2 * (2 : ℝ)⁻¹ by funext t; ring]
      exact (hx2.mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 3 / (3 * B)) (2 * x ^ 2 / B) x := by
      rw [show (fun t : ℝ => 2 * t ^ 3 / (3 * B)) = fun t => 2 * t ^ 3 * (3 * B)⁻¹ by funext t; ring,
          show 2 * x ^ 2 / B = 2 * (3 * x ^ 2) * (3 * B)⁻¹ by field_simp [hB]]
      exact (hx3.const_mul 2).mul_const (3 * B)⁻¹
    have h3 : HasDerivAt (fun t : ℝ => t ^ 4 / (4 * B ^ 2)) (x ^ 3 / B ^ 2) x := by
      rw [show (fun t : ℝ => t ^ 4 / (4 * B ^ 2)) = fun t => t ^ 4 * (4 * B ^ 2)⁻¹ by funext t; ring,
          show x ^ 3 / B ^ 2 = 4 * x ^ 3 * (4 * B ^ 2)⁻¹ by field_simp [hB]]
      exact hx4.mul_const (4 * B ^ 2)⁻¹
    rw [show x * (1 - x / B) ^ 2 = x - 2 * x ^ 2 / B + x ^ 3 / B ^ 2 by field_simp [hB]; ring]
    exact (h1.sub h2).add h3
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 B)]
  dsimp [P]; field_simp [hB]; ring

/-- Closed form of the negative-side layer integral `∫_0^s t (1 + t/B)² dt`. -/
theorem neg_layer_integral {B s : ℝ} (hB : B ≠ 0) :
    ∫ t in (0 : ℝ)..s, t * (1 + t / B) ^ 2 =
      s ^ 2 / 2 + 2 * s ^ 3 / (3 * B) + s ^ 4 / (4 * B ^ 2) := by
  let P : ℝ → ℝ := fun t => t ^ 2 / 2 + 2 * t ^ 3 / (3 * B) + t ^ 4 / (4 * B ^ 2)
  have hd : ∀ t ∈ uIcc 0 s, HasDerivAt P (t * (1 + t / B) ^ 2) t := by
    intro t _
    have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      have hr := ht.mul ht
      rw [show (fun x : ℝ => x ^ 2) = fun x => x * x by funext x; ring,
          show 2 * t = 1 * t + t * 1 by ring]; exact hr
    have ht3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      have hr := ht2.mul ht
      rw [show (fun x : ℝ => x ^ 3) = fun x => x ^ 2 * x by funext x; ring,
          show 3 * t ^ 2 = 2 * t * t + t ^ 2 * 1 by ring]; exact hr
    have ht4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t := by
      have hr := ht3.mul ht
      rw [show (fun x : ℝ => x ^ 4) = fun x => x ^ 3 * x by funext x; ring,
          show 4 * t ^ 3 = 3 * t ^ 2 * t + t ^ 3 * 1 by ring]; exact hr
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      rw [show (fun x : ℝ => x ^ 2 / 2) = fun x => x ^ 2 * (2 : ℝ)⁻¹ by funext x; ring]
      exact (ht2.mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / (3 * B)) (2 * t ^ 2 / B) t := by
      rw [show (fun x : ℝ => 2 * x ^ 3 / (3 * B)) = fun x => 2 * x ^ 3 * (3 * B)⁻¹ by funext x; ring,
          show 2 * t ^ 2 / B = 2 * (3 * t ^ 2) * (3 * B)⁻¹ by field_simp [hB]]
      exact (ht3.const_mul 2).mul_const (3 * B)⁻¹
    have h3 : HasDerivAt (fun x : ℝ => x ^ 4 / (4 * B ^ 2)) (t ^ 3 / B ^ 2) t := by
      rw [show (fun x : ℝ => x ^ 4 / (4 * B ^ 2)) = fun x => x ^ 4 * (4 * B ^ 2)⁻¹ by funext x; ring,
          show t ^ 3 / B ^ 2 = 4 * t ^ 3 * (4 * B ^ 2)⁻¹ by field_simp [hB]]
      exact ht4.mul_const (4 * B ^ 2)⁻¹
    rw [show t * (1 + t / B) ^ 2 = t + 2 * t ^ 2 / B + t ^ 3 / B ^ 2 by field_simp [hB]; ring]
    exact (h1.add h2).add h3
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 s)]
  dsimp [P]; ring

/-- Exact negative-side cancellation integral: `∫_0^{B/3} t (1 + t/B)² dt = B² / 12`. -/
theorem cancel_neg_integral {B : ℝ} (hB : B ≠ 0) :
    ∫ t in (0 : ℝ)..(B / 3), t * (1 + t / B) ^ 2 = B ^ 2 / 12 := by
  rw [neg_layer_integral hB]; field_simp [hB]; ring

/-- Cancellation identity equating the positive- and negative-side layer integrals. -/
theorem cancel_eq {B : ℝ} (hB : B ≠ 0) :
    ∫ x in (0 : ℝ)..B, x * (1 - x / B) ^ 2 = ∫ t in (0 : ℝ)..(B / 3), t * (1 + t / B) ^ 2 := by
  rw [cancel_pos_integral hB, cancel_neg_integral hB]

/-- Short-extent strict surplus: for `0 ≤ s` and `3s < B`,
`B² / 12 - ∫_0^s t (1 + t/B)² dt > 0`. -/
theorem short_extent_surplus_pos {B s : ℝ} (hs : 0 ≤ s) (hB : 3 * s < B) :
    0 < B ^ 2 / 12 - ∫ t in (0 : ℝ)..s, t * (1 + t / B) ^ 2 := by
  have hBp : 0 < B := by linarith
  rw [← cancel_neg_integral hBp.ne']
  have hc : Continuous (fun t : ℝ => t * (1 + t / B) ^ 2) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (B / 3))]
  simp only [add_sub_cancel_left]
  have hsB : s < B / 3 := by linarith
  apply integral_pos hsB hc.continuousOn
  · intro t ht
    have ht0 : 0 ≤ t := hs.trans ht.1.le
    exact mul_nonneg ht0 (sq_nonneg _)
  · refine ⟨B / 3, ⟨hsB.le, le_rfl⟩, ?_⟩
    have : 0 < B / 3 := by linarith
    positivity

/-- Monotonicity of the short-extent surplus in `B`: for `0 ≤ s` and `0 < B₁ ≤ B₂`,
`B₁²/12 - ∫_0^s t(1 + t/B₁)² dt ≤ B₂²/12 - ∫_0^s t(1 + t/B₂)² dt`. -/
theorem short_extent_mono_B {s B₁ B₂ : ℝ} (hs : 0 ≤ s) (hB₁ : 0 < B₁) (hB : B₁ ≤ B₂) :
    B₁ ^ 2 / 12 - ∫ t in (0 : ℝ)..s, t * (1 + t / B₁) ^ 2 ≤
    B₂ ^ 2 / 12 - ∫ t in (0 : ℝ)..s, t * (1 + t / B₂) ^ 2 := by
  have hB₂ : 0 < B₂ := hB₁.trans_le hB
  rw [neg_layer_integral hB₁.ne', neg_layer_integral hB₂.ne']
  have h1 : B₁ ^ 2 / 12 ≤ B₂ ^ 2 / 12 := by nlinarith
  have h2 : 2 * s ^ 3 / (3 * B₂) ≤ 2 * s ^ 3 / (3 * B₁) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h3 : s ^ 4 / (4 * B₂ ^ 2) ≤ s ^ 4 / (4 * B₁ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  linarith

/-- Combined short-extent positivity for a layer with `0 ≤ ℓ₀ ≤ H₀`, `H₀ > 0`, `0 ≤ s < Q/3 < P/3`:
`H₀² (P²/12 - I(s, P)) - ℓ₀² (Q²/12 - I(s, Q)) > 0`. -/
theorem short_extent_layer_pos {H₀ ℓ₀ P Q s : ℝ}
    (hℓ : 0 ≤ ℓ₀) (hℓH : ℓ₀ ≤ H₀) (hH : 0 < H₀)
    (hs : 0 ≤ s) (hsQ : 3 * s < Q) (hQP : Q ≤ P) (hstrict : ℓ₀ < H₀ ∨ Q < P) :
    0 < H₀ ^ 2 * (P ^ 2 / 12 - ∫ t in (0 : ℝ)..s, t * (1 + t / P) ^ 2) -
        ℓ₀ ^ 2 * (Q ^ 2 / 12 - ∫ t in (0 : ℝ)..s, t * (1 + t / Q) ^ 2) := by
  have hQp : 0 < Q := by linarith
  have hsurpQ : 0 < Q ^ 2 / 12 - ∫ t in (0 : ℝ)..s, t * (1 + t / Q) ^ 2 :=
    short_extent_surplus_pos hs hsQ
  have hmono := short_extent_mono_B hs hQp hQP
  have hsq : ℓ₀ ^ 2 ≤ H₀ ^ 2 := pow_le_pow_left₀ hℓ hℓH 2
  have hHsq : 0 < H₀ ^ 2 := sq_pos_of_pos hH
  rcases hstrict with hltH | hltP
  · have hsq_lt : ℓ₀ ^ 2 < H₀ ^ 2 := pow_lt_pow_left₀ hltH hℓ (by decide)
    have h1 := mul_le_mul_of_nonneg_left hmono hHsq.le
    have h2 := mul_lt_mul_of_pos_right hsq_lt hsurpQ
    linarith
  · have hPp : 0 < P := hQp.trans hltP
    have hmono_lt : Q ^ 2 / 12 - ∫ t in (0 : ℝ)..s, t * (1 + t / Q) ^ 2 <
        P ^ 2 / 12 - ∫ t in (0 : ℝ)..s, t * (1 + t / P) ^ 2 := by
      rw [neg_layer_integral hQp.ne', neg_layer_integral hPp.ne']
      have h1 : Q ^ 2 / 12 < P ^ 2 / 12 := by nlinarith
      have h2 : 2 * s ^ 3 / (3 * P) ≤ 2 * s ^ 3 / (3 * Q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h3 : s ^ 4 / (4 * P ^ 2) ≤ s ^ 4 / (4 * Q ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith
    have h1 := mul_lt_mul_of_pos_left hmono_lt hHsq
    have h2 := mul_le_mul_of_nonneg_right hsq hsurpQ.le
    linarith

/-! ### 2. Bernstein Polynomials & Exact Slope-Certificate Coefficients -/

/-- Quadratic Bernstein polynomial on `[0, 1]`. -/
def bern2 (c0 c1 c2 τ : ℝ) : ℝ :=
  c0 * (1 - τ) ^ 2 + 2 * c1 * (1 - τ) * τ + c2 * τ ^ 2

/-- Quartic Bernstein polynomial on `[0, 1]`. -/
def bern4 (c0 c1 c2 c3 c4 τ : ℝ) : ℝ :=
  c0 * (1 - τ) ^ 4 + 4 * c1 * (1 - τ) ^ 3 * τ + 6 * c2 * (1 - τ) ^ 2 * τ ^ 2 +
  4 * c3 * (1 - τ) * τ ^ 3 + c4 * τ ^ 4

theorem bern2_sq (u v τ : ℝ) :
    (u * (1 - τ) + v * τ) ^ 2 = bern2 (u ^ 2) (u * v) (v ^ 2) τ := by
  unfold bern2; ring

theorem bern2_nonneg {c0 c1 c2 τ : ℝ}
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ bern2 c0 c1 c2 τ := by
  unfold bern2
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  positivity

theorem bern4_nonneg {c0 c1 c2 c3 c4 τ : ℝ}
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ bern4 c0 c1 c2 c3 c4 τ := by
  unfold bern4
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  positivity

theorem bern4_const (c τ : ℝ) : bern4 c c c c c τ = c := by
  unfold bern4; ring

theorem bern4_add (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 τ : ℝ) :
    bern4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) τ =
    bern4 a0 a1 a2 a3 a4 τ + bern4 b0 b1 b2 b3 b4 τ := by
  unfold bern4; ring

theorem bern4_sub (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 τ : ℝ) :
    bern4 (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) (a4 - b4) τ =
    bern4 a0 a1 a2 a3 a4 τ - bern4 b0 b1 b2 b3 b4 τ := by
  unfold bern4; ring

theorem bern4_smul (k c0 c1 c2 c3 c4 τ : ℝ) :
    bern4 (k * c0) (k * c1) (k * c2) (k * c3) (k * c4) τ =
    k * bern4 c0 c1 c2 c3 c4 τ := by
  unfold bern4; ring

/-- **Exact 5-Coefficient Quartic Bernstein Integral Formula** (from `0thomas-2`,
"Slope certificates for one side"):
for any segment `[l, r]`, endpoint values `p, q`, and `τ ∈ [0, 1]`, putting `x = l + τ (r - l)`
and `L(t) = p * (1 - (t-l)/(r-l)) + q * ((t-l)/(r-l))`:
`12 ∫_l^x t L(t)² dt = (r - l) * bern4 0 c1 c2 c3 c4 τ`. -/
theorem bern4_integral_exact {l r p q τ : ℝ} (hlr : l ≠ r) :
    let x := l + τ * (r - l)
    let L := fun t => p * (1 - (t - l) / (r - l)) + q * ((t - l) / (r - l))
    12 * ∫ t in l..x, t * L t ^ 2 =
      (r - l) * bern4
        0
        (3 * l * p ^ 2)
        ((3 * l + r) * p ^ 2 + 2 * l * p * q)
        ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2)
        ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2)
        τ := by
  intro x L
  let B : ℝ → ℝ := fun u =>
    (r - l) * bern4
      0
      (3 * l * p ^ 2)
      ((3 * l + r) * p ^ 2 + 2 * l * p * q)
      ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2)
      ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2)
      ((u - l) / (r - l))
  have hrl : r - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlr)
  have hd : ∀ t ∈ uIcc l x, HasDerivAt B (12 * (t * L t ^ 2)) t := by
    intro t _
    have hτd : HasDerivAt (fun u => (u - l) / (r - l)) (1 / (r - l)) t := by
      have hs := ((hasDerivAt_id t).sub_const l).mul_const ((r - l)⁻¹)
      rw [show (fun u => (u - l) / (r - l)) = fun u => (u - l) * (r - l)⁻¹ by funext u; ring,
          show 1 / (r - l) = 1 * (r - l)⁻¹ by ring]; exact hs
    have h1τ : HasDerivAt (fun u => 1 - (u - l) / (r - l)) (-(1 / (r - l))) t := by
      have hs := (hasDerivAt_const t (1 : ℝ)).sub hτd
      rw [show -(1 / (r - l)) = 0 - 1 / (r - l) by ring]; exact hs
    have h1τ_p2 : HasDerivAt (fun u => (1 - (u - l) / (r - l)) ^ 2)
        (2 * (1 - (t - l) / (r - l)) * (-(1 / (r - l)))) t := by
      have hr := h1τ.mul h1τ
      rw [show (fun u => (1 - (u - l) / (r - l)) ^ 2) =
            fun u => (1 - (u - l) / (r - l)) * (1 - (u - l) / (r - l)) by funext u; ring,
          show 2 * (1 - (t - l) / (r - l)) * (-(1 / (r - l))) =
            (-(1 / (r - l))) * (1 - (t - l) / (r - l)) +
            (1 - (t - l) / (r - l)) * (-(1 / (r - l))) by ring]; exact hr
    have h1τ_p3 : HasDerivAt (fun u => (1 - (u - l) / (r - l)) ^ 3)
        (3 * (1 - (t - l) / (r - l)) ^ 2 * (-(1 / (r - l)))) t := by
      have hr := h1τ_p2.mul h1τ
      rw [show (fun u => (1 - (u - l) / (r - l)) ^ 3) =
            fun u => (1 - (u - l) / (r - l)) ^ 2 * (1 - (u - l) / (r - l)) by funext u; ring,
          show 3 * (1 - (t - l) / (r - l)) ^ 2 * (-(1 / (r - l))) =
            2 * (1 - (t - l) / (r - l)) * (-(1 / (r - l))) * (1 - (t - l) / (r - l)) +
            (1 - (t - l) / (r - l)) ^ 2 * (-(1 / (r - l))) by ring]; exact hr
    have hτ_p2 : HasDerivAt (fun u => ((u - l) / (r - l)) ^ 2)
        (2 * ((t - l) / (r - l)) * (1 / (r - l))) t := by
      have hr := hτd.mul hτd
      rw [show (fun u => ((u - l) / (r - l)) ^ 2) =
            fun u => ((u - l) / (r - l)) * ((u - l) / (r - l)) by funext u; ring,
          show 2 * ((t - l) / (r - l)) * (1 / (r - l)) =
            (1 / (r - l)) * ((t - l) / (r - l)) + ((t - l) / (r - l)) * (1 / (r - l)) by ring]; exact hr
    have hτ_p3 : HasDerivAt (fun u => ((u - l) / (r - l)) ^ 3)
        (3 * ((t - l) / (r - l)) ^ 2 * (1 / (r - l))) t := by
      have hr := hτ_p2.mul hτd
      rw [show (fun u => ((u - l) / (r - l)) ^ 3) =
            fun u => ((u - l) / (r - l)) ^ 2 * ((u - l) / (r - l)) by funext u; ring,
          show 3 * ((t - l) / (r - l)) ^ 2 * (1 / (r - l)) =
            2 * ((t - l) / (r - l)) * (1 / (r - l)) * ((t - l) / (r - l)) +
            ((t - l) / (r - l)) ^ 2 * (1 / (r - l)) by ring]; exact hr
    have hτ_p4 : HasDerivAt (fun u => ((u - l) / (r - l)) ^ 4)
        (4 * ((t - l) / (r - l)) ^ 3 * (1 / (r - l))) t := by
      have hr := hτ_p3.mul hτd
      rw [show (fun u => ((u - l) / (r - l)) ^ 4) =
            fun u => ((u - l) / (r - l)) ^ 3 * ((u - l) / (r - l)) by funext u; ring,
          show 4 * ((t - l) / (r - l)) ^ 3 * (1 / (r - l)) =
            3 * ((t - l) / (r - l)) ^ 2 * (1 / (r - l)) * ((t - l) / (r - l)) +
            ((t - l) / (r - l)) ^ 3 * (1 / (r - l)) by ring]; exact hr
    have hBd : HasDerivAt B
        ((r - l) * (
          4 * (3 * l * p ^ 2) * (3 * (1 - (t - l) / (r - l)) ^ 2 * (-(1 / (r - l))) * ((t - l) / (r - l)) +
            (1 - (t - l) / (r - l)) ^ 3 * (1 / (r - l))) +
          6 * ((3 * l + r) * p ^ 2 + 2 * l * p * q) *
            (2 * (1 - (t - l) / (r - l)) * (-(1 / (r - l))) * ((t - l) / (r - l)) ^ 2 +
            (1 - (t - l) / (r - l)) ^ 2 * (2 * ((t - l) / (r - l)) * (1 / (r - l)))) +
          4 * ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2) *
            ((-(1 / (r - l))) * ((t - l) / (r - l)) ^ 3 +
            (1 - (t - l) / (r - l)) * (3 * ((t - l) / (r - l)) ^ 2 * (1 / (r - l)))) +
          ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2) *
            (4 * ((t - l) / (r - l)) ^ 3 * (1 / (r - l))))) t := by
      have ha1 := (h1τ_p3.mul hτd).const_mul (4 * (3 * l * p ^ 2))
      have ha2 := (h1τ_p2.mul hτ_p2).const_mul (6 * ((3 * l + r) * p ^ 2 + 2 * l * p * q))
      have ha3 := (h1τ.mul hτ_p3).const_mul (4 * ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2))
      have ha4 := hτ_p4.const_mul ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2)
      have hsum := (((ha1.add ha2).add ha3).add ha4).const_mul (r - l)
      have hfun_eq : B = fun u => (r - l) * (
          4 * (3 * l * p ^ 2) * ((1 - (u - l) / (r - l)) ^ 3 * ((u - l) / (r - l))) +
          6 * ((3 * l + r) * p ^ 2 + 2 * l * p * q) * ((1 - (u - l) / (r - l)) ^ 2 * ((u - l) / (r - l)) ^ 2) +
          4 * ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2) * ((1 - (u - l) / (r - l)) * ((u - l) / (r - l)) ^ 3) +
          ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2) * ((u - l) / (r - l)) ^ 4) := by
        funext u; dsimp [B, bern4]; ring
      rw [hfun_eq]
      exact hsum.congr_deriv (by ring)
    exact hBd.congr_deriv (by dsimp [L]; field_simp [hrl]; ring)
  have hint := integral_eq_sub_of_hasDerivAt hd
    ((by dsimp [L]; fun_prop : Continuous (fun t => 12 * (t * L t ^ 2))).intervalIntegrable l x)
  rw [intervalIntegral.integral_const_mul] at hint
  have hBl : B l = 0 := by dsimp [B, bern4]; simp
  have hBx : B x = (r - l) * bern4 0 (3 * l * p ^ 2)
      ((3 * l + r) * p ^ 2 + 2 * l * p * q)
      ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2)
      ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2) τ := by
    dsimp [B, x]; congr 2; field_simp [hrl]; ring
  linarith

/-- Soundness of the 5-column rational slope test on a segment `[l, r]`:
given prior accumulated `(G0, D0)` and affine lower/upper bounds on `L`/`U` over `[l, r]`,
if `ρ * D_i ≤ N_i` for all 5 Bernstein coefficients (including prior integrals), then
`ρ * (D0 + 12 ∫_l^x t U(t)² dt) ≤ G0 + 12 ∫_l^x t L(t)² dt` for ALL `x ∈ [l, r]`! -/
theorem slope_segment_sound {l r G0 D0 p q p' q' ρ : ℝ}
    (hl : 0 ≤ l) (hlr : l < r) (hρ : 0 ≤ ρ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (L U : ℝ → ℝ)
    (hLc : ContinuousOn L (Icc l r)) (hUc : ContinuousOn U (Icc l r))
    (hL_ge : ∀ t ∈ Icc l r, p * (1 - (t - l) / (r - l)) + q * ((t - l) / (r - l)) ≤ L t)
    (hU_nn : ∀ t ∈ Icc l r, 0 ≤ U t)
    (hU_le : ∀ t ∈ Icc l r, U t ≤ p' * (1 - (t - l) / (r - l)) + q' * ((t - l) / (r - l)))
    (hc0 : ρ * D0 ≤ G0)
    (hc1 : ρ * (D0 + (r - l) * (3 * l * p' ^ 2)) ≤ G0 + (r - l) * (3 * l * p ^ 2))
    (hc2 : ρ * (D0 + (r - l) * ((3 * l + r) * p' ^ 2 + 2 * l * p' * q')) ≤
      G0 + (r - l) * ((3 * l + r) * p ^ 2 + 2 * l * p * q))
    (hc3 : ρ * (D0 + (r - l) * ((3 * l + r) * p' ^ 2 + 2 * (l + r) * p' * q' + l * q' ^ 2)) ≤
      G0 + (r - l) * ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2))
    (hc4 : ρ * (D0 + (r - l) * ((3 * l + r) * p' ^ 2 + 2 * (l + r) * p' * q' + (l + 3 * r) * q' ^ 2)) ≤
      G0 + (r - l) * ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2))
    {x : ℝ} (hxl : l ≤ x) (hxr : x ≤ r) :
    ρ * (D0 + 12 * ∫ t in l..x, t * U t ^ 2) ≤ G0 + 12 * ∫ t in l..x, t * L t ^ 2 := by
  have hrl : 0 < r - l := sub_pos.mpr hlr
  let τ := (x - l) / (r - l)
  have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hxl) hrl.le
  have hτ1 : τ ≤ 1 := (div_le_one hrl).mpr (by linarith)
  have hx_eq : x = l + τ * (r - l) := by dsimp [τ]; field_simp [hrl.ne']; ring
  let Llin := fun t => p * (1 - (t - l) / (r - l)) + q * ((t - l) / (r - l))
  let Ulin := fun t => p' * (1 - (t - l) / (r - l)) + q' * ((t - l) / (r - l))
  have hmonoL : ∫ t in l..x, t * Llin t ^ 2 ≤ ∫ t in l..x, t * L t ^ 2 := by
    apply integral_mono_on hxl
      ((by dsimp [Llin]; fun_prop : Continuous _).intervalIntegrable l x)
      (((continuousOn_id.mul ((hLc.pow 2))).mono (Icc_subset_Icc_right hxr)).intervalIntegrable_of_Icc hxl)
    intro t ht
    have htI : t ∈ Icc l r := ⟨ht.1, ht.2.trans hxr⟩
    have hLlin_nn : 0 ≤ Llin t := by
      dsimp [Llin]
      have h1 : 0 ≤ (t - l) / (r - l) := div_nonneg (sub_nonneg.mpr ht.1) hrl.le
      have h2 : 0 ≤ 1 - (t - l) / (r - l) := by
        rw [sub_nonneg, div_le_one hrl]; linarith [htI.2]
      positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLlin_nn (hL_ge t htI) 2) (hl.trans ht.1)
  have hmonoU : ∫ t in l..x, t * U t ^ 2 ≤ ∫ t in l..x, t * Ulin t ^ 2 := by
    apply integral_mono_on hxl
      (((continuousOn_id.mul ((hUc.pow 2))).mono (Icc_subset_Icc_right hxr)).intervalIntegrable_of_Icc hxl)
      ((by dsimp [Ulin]; fun_prop : Continuous _).intervalIntegrable l x)
    intro t ht
    have htI : t ∈ Icc l r := ⟨ht.1, ht.2.trans hxr⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hU_nn t htI) (hU_le t htI) 2) (hl.trans ht.1)
  have hbernL := bern4_integral_exact (l := l) (r := r) (p := p) (q := q) (τ := τ) hlr.ne
  have hbernU := bern4_integral_exact (l := l) (r := r) (p := p') (q := q') (τ := τ) hlr.ne
  rw [← hx_eq] at hbernL hbernU
  have hbern_diff : 0 ≤
      (G0 + (r - l) * bern4 0 (3 * l * p ^ 2)
        ((3 * l + r) * p ^ 2 + 2 * l * p * q)
        ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2)
        ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2) τ) -
      ρ * (D0 + (r - l) * bern4 0 (3 * l * p' ^ 2)
        ((3 * l + r) * p' ^ 2 + 2 * l * p' * q')
        ((3 * l + r) * p' ^ 2 + 2 * (l + r) * p' * q' + l * q' ^ 2)
        ((3 * l + r) * p' ^ 2 + 2 * (l + r) * p' * q' + (l + 3 * r) * q' ^ 2) τ) := by
    have heq :
        (G0 + (r - l) * bern4 0 (3 * l * p ^ 2)
          ((3 * l + r) * p ^ 2 + 2 * l * p * q)
          ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2)
          ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2) τ) -
        ρ * (D0 + (r - l) * bern4 0 (3 * l * p' ^ 2)
          ((3 * l + r) * p' ^ 2 + 2 * l * p' * q')
          ((3 * l + r) * p' ^ 2 + 2 * (l + r) * p' * q' + l * q' ^ 2)
          ((3 * l + r) * p' ^ 2 + 2 * (l + r) * p' * q' + (l + 3 * r) * q' ^ 2) τ) =
        bern4
          (G0 - ρ * D0)
          ((G0 + (r - l) * (3 * l * p ^ 2)) - ρ * (D0 + (r - l) * (3 * l * p' ^ 2)))
          ((G0 + (r - l) * ((3 * l + r) * p ^ 2 + 2 * l * p * q)) -
            ρ * (D0 + (r - l) * ((3 * l + r) * p' ^ 2 + 2 * l * p' * q')))
          ((G0 + (r - l) * ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + l * q ^ 2)) -
            ρ * (D0 + (r - l) * ((3 * l + r) * p' ^ 2 + 2 * (l + r) * p' * q' + l * q' ^ 2)))
          ((G0 + (r - l) * ((3 * l + r) * p ^ 2 + 2 * (l + r) * p * q + (l + 3 * r) * q ^ 2)) -
            ρ * (D0 + (r - l) * ((3 * l + r) * p' ^ 2 + 2 * (l + r) * p' * q' + (l + 3 * r) * q' ^ 2)))
          τ := by
      unfold bern4; ring
    rw [heq]
    exact bern4_nonneg (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hτ0 hτ1
  nlinarith

/-- Quadratic Bernstein atom test for `z ∈ [1, zmax]`:
if `z * f = d * z - (d - a)`, `u0, u1` give an affine lower bound on `z * L(f)` at `z = 1, zmax`,
and `v0, v1` give an affine upper bound on `z * (A + f)` at `z = 1, zmax`, then checking the
3 Bernstein coefficients of `G_a + C * z² L(f)² - ρ * (D_a + C * z² (A + f)²)` (with `C ≥ 0, ρ ≥ 0`)
proves the inequality for ALL `z ∈ [1, zmax]`! -/
theorem atom_bern2_sound {Ga Da C ρ zmin zmax z u0 u1 v0 v1 lf uf : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hzlt : zmin < zmax) (hz0 : zmin ≤ z) (hz1 : z ≤ zmax)
    (hL_nn : 0 ≤ u0 * (1 - (z - zmin) / (zmax - zmin)) + u1 * ((z - zmin) / (zmax - zmin)))
    (hL : u0 * (1 - (z - zmin) / (zmax - zmin)) + u1 * ((z - zmin) / (zmax - zmin)) ≤ lf)
    (hU_nn : 0 ≤ uf)
    (hU : uf ≤ v0 * (1 - (z - zmin) / (zmax - zmin)) + v1 * ((z - zmin) / (zmax - zmin)))
    (hc0 : ρ * (Da + C * v0 ^ 2) ≤ Ga + C * u0 ^ 2)
    (hc1 : ρ * (Da + C * (v0 * v1)) ≤ Ga + C * (u0 * u1))
    (hc2 : ρ * (Da + C * v1 ^ 2) ≤ Ga + C * u1 ^ 2) :
    ρ * (Da + C * uf ^ 2) ≤ Ga + C * lf ^ 2 := by
  let τ := (z - zmin) / (zmax - zmin)
  have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hz0) (sub_pos.mpr hzlt).le
  have hτ1 : τ ≤ 1 := (div_le_one (sub_pos.mpr hzlt)).mpr (by linarith)
  have hbL : bern2 (u0 ^ 2) (u0 * u1) (u1 ^ 2) τ ≤ lf ^ 2 := by
    rw [← bern2_sq]; exact pow_le_pow_left₀ hL_nn hL 2
  have hbU : uf ^ 2 ≤ bern2 (v0 ^ 2) (v0 * v1) (v1 ^ 2) τ := by
    rw [← bern2_sq]; exact pow_le_pow_left₀ hU_nn hU 2
  have hdiff : 0 ≤ (Ga + C * bern2 (u0 ^ 2) (u0 * u1) (u1 ^ 2) τ) -
      ρ * (Da + C * bern2 (v0 ^ 2) (v0 * v1) (v1 ^ 2) τ) := by
    have heq : (Ga + C * bern2 (u0 ^ 2) (u0 * u1) (u1 ^ 2) τ) -
        ρ * (Da + C * bern2 (v0 ^ 2) (v0 * v1) (v1 ^ 2) τ) =
        bern2 ((Ga + C * u0 ^ 2) - ρ * (Da + C * v0 ^ 2))
              ((Ga + C * (u0 * u1)) - ρ * (Da + C * (v0 * v1)))
              ((Ga + C * u1 ^ 2) - ρ * (Da + C * v1 ^ 2)) τ := by
      unfold bern2; ring
    rw [heq]
    exact bern2_nonneg (by linarith) (by linarith) (by linarith) hτ0 hτ1
  have h1 : C * bern2 (u0 ^ 2) (u0 * u1) (u1 ^ 2) τ ≤ C * lf ^ 2 :=
    mul_le_mul_of_nonneg_left hbL hC
  have h2 : ρ * (C * uf ^ 2) ≤ ρ * (C * bern2 (v0 ^ 2) (v0 * v1) (v1 ^ 2) τ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbU hC) hρ
  linarith

/-! ### 3. Joining the Cuts -/

/-- Cut-joining lemma (`0thomas-2`, "Joining the cuts"):
if `g + j < 0`, `g ≤ u`, `j ≤ v`, `0 ≤ u + v`, and `-12 ≤ g`, `-12 ≤ j`, then there exists
a common slope `h ∈ [-12, 12]` satisfying `g ≤ h ≤ u` and `j ≤ -h ≤ v`. -/
theorem join_cuts {g j u v : ℝ}
    (hgj : g + j < 0) (hgu : g ≤ u) (hjv : j ≤ v) (huv : 0 ≤ u + v)
    (hg12 : -12 ≤ g) (hj12 : -12 ≤ j) :
    ∃ h : ℝ, -12 ≤ h ∧ h ≤ 12 ∧ g ≤ h ∧ h ≤ u ∧ j ≤ -h ∧ -h ≤ v := by
  refine ⟨max g (-v), ?_, ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · exact hg12.trans (le_max_left _ _)
  · exact max_le (by linarith) (by linarith)
  · exact max_le hgu (by linarith)
  · have : max g (-v) ≤ -j := max_le (by linarith) (by linarith)
    linarith
  · have := le_max_right g (-v); linarith

/-! ### 4. Equal-Level Width Bound (Equations (9)–(10)) -/

/-- Exact equal-level cancellation constants:
`∫_0^1 x(1-x)² dx = 1/12`, `∫_0^{1/3} t(1+t)² dt = 1/12`, and
`∫_0^1 x²(1-x) dx + ∫_0^{1/3} t²(1+t) dt = 8/81`. -/
theorem equal_level_tau_coeff :
    (∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x)) + (∫ t in (0 : ℝ)..(1 / 3 : ℝ), t ^ 2 * (1 + t)) = 8 / 81 := by
  have h1 : ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x) = 1 / 12 := by
    let P : ℝ → ℝ := fun x => x ^ 3 / 3 - x ^ 4 / 4
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt P (x ^ 2 * (1 - x)) x := by
      intro x _
      have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have hx2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        have hr := hx.mul hx
        rw [show (fun t : ℝ => t ^ 2) = fun t => t * t by funext t; ring,
            show 2 * x = 1 * x + x * 1 by ring]; exact hr
      have hx3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
        have hr := hx2.mul hx
        rw [show (fun t : ℝ => t ^ 3) = fun t => t ^ 2 * t by funext t; ring,
            show 3 * x ^ 2 = 2 * x * x + x ^ 2 * 1 by ring]; exact hr
      have hx4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
        have hr := hx3.mul hx
        rw [show (fun t : ℝ => t ^ 4) = fun t => t ^ 3 * t by funext t; ring,
            show 4 * x ^ 3 = 3 * x ^ 2 * x + x ^ 3 * 1 by ring]; exact hr
      have h1 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
        rw [show (fun t : ℝ => t ^ 3 / 3) = fun t => t ^ 3 * (3 : ℝ)⁻¹ by funext t; ring,
            show x ^ 2 = 3 * x ^ 2 * (3 : ℝ)⁻¹ by ring]; exact hx3.mul_const (3 : ℝ)⁻¹
      have h2 : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := by
        rw [show (fun t : ℝ => t ^ 4 / 4) = fun t => t ^ 4 * (4 : ℝ)⁻¹ by funext t; ring,
            show x ^ 3 = 4 * x ^ 3 * (4 : ℝ)⁻¹ by ring]; exact hx4.mul_const (4 : ℝ)⁻¹
      rw [show x ^ 2 * (1 - x) = x ^ 2 - x ^ 3 by ring]; exact h1.sub h2
    rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    dsimp [P]; norm_num
  have h2 : ∫ t in (0 : ℝ)..(1 / 3 : ℝ), t ^ 2 * (1 + t) = 5 / 324 := by
    let P : ℝ → ℝ := fun t => t ^ 3 / 3 + t ^ 4 / 4
    have hd : ∀ t ∈ uIcc (0 : ℝ) (1 / 3 : ℝ), HasDerivAt P (t ^ 2 * (1 + t)) t := by
      intro t _
      have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        have hr := ht.mul ht
        rw [show (fun x : ℝ => x ^ 2) = fun x => x * x by funext x; ring,
            show 2 * t = 1 * t + t * 1 by ring]; exact hr
      have ht3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        have hr := ht2.mul ht
        rw [show (fun x : ℝ => x ^ 3) = fun x => x ^ 2 * x by funext x; ring,
            show 3 * t ^ 2 = 2 * t * t + t ^ 2 * 1 by ring]; exact hr
      have ht4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t := by
        have hr := ht3.mul ht
        rw [show (fun x : ℝ => x ^ 4) = fun x => x ^ 3 * x by funext x; ring,
            show 4 * t ^ 3 = 3 * t ^ 2 * t + t ^ 3 * 1 by ring]; exact hr
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
        rw [show (fun x : ℝ => x ^ 3 / 3) = fun x => x ^ 3 * (3 : ℝ)⁻¹ by funext x; ring,
            show t ^ 2 = 3 * t ^ 2 * (3 : ℝ)⁻¹ by ring]; exact ht3.mul_const (3 : ℝ)⁻¹
      have h2 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
        rw [show (fun x : ℝ => x ^ 4 / 4) = fun x => x ^ 4 * (4 : ℝ)⁻¹ by funext x; ring,
            show t ^ 3 = 4 * t ^ 3 * (4 : ℝ)⁻¹ by ring]; exact ht4.mul_const (4 : ℝ)⁻¹
      rw [show t ^ 2 * (1 + t) = t ^ 2 + t ^ 3 by ring]; exact h1.add h2
    rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 3))]
    dsimp [P]; norm_num
  rw [h1, h2]; norm_num

/-- **Equal-Level Layer Lower Bound (Equation (9) of `0thomas-2`)**:
for a convex layer crossing `x = 0` and extending to `x = -s` with `1/3 ≤ s ≤ d`,
with width `w` satisfying `w(x) ≥ (1 - x) w₀ + x τ` on `[0, 1]`,
`w(-t) ≤ (1 + t) w₀ - t τ` on `[0, 1/3]` (from concavity of `w` and `w(1) ≥ τ`),
and `w(-t) ≤ Δ(t)` on `[1/3, s]` (with `Δ(t) ≥ 0` on `[1/3, d]`):
`∫_{-s}^1 x (1 - x) w(x) dx ≥ (8 / 81) * τ - ∫_{1/3}^d t (1 + t) Δ(t) dt`. -/
theorem equal_level_layer_bound {w Δ : ℝ → ℝ} {w₀ τ s d : ℝ}
    (hs1 : 1 / 3 ≤ s) (hsd : s ≤ d)
    (hwc : ContinuousOn w (Icc (-s) 1)) (hΔc : ContinuousOn Δ (Icc (1 / 3) d))
    (hpos_w : ∀ x ∈ Icc (0 : ℝ) 1, (1 - x) * w₀ + x * τ ≤ w x)
    (hneg_w : ∀ t ∈ Icc (0 : ℝ) (1 / 3 : ℝ), w (-t) ≤ (1 + t) * w₀ - t * τ)
    (htail_w : ∀ t ∈ Icc (1 / 3 : ℝ) s, w (-t) ≤ Δ t)
    (hΔ_nn : ∀ t ∈ Icc (1 / 3 : ℝ) d, 0 ≤ Δ t) :
    (8 / 81 : ℝ) * τ - ∫ t in (1 / 3 : ℝ)..d, t * (1 + t) * Δ t ≤
      ∫ x in (-s)..1, x * (1 - x) * w x := by
  have hi : ∀ a b, a ∈ Icc (-s) 1 → b ∈ Icc (-s) 1 → a ≤ b →
      IntervalIntegrable (fun x => x * (1 - x) * w x) volume a b := by
    intro a b ha hb hab
    exact ((by fun_prop : ContinuousOn (fun x => x * (1 - x)) (Icc a b)).mul
      (hwc.mono (Icc_subset_Icc ha.1 hb.2))).intervalIntegrable_of_Icc hab
  have hs0 : 0 ≤ s := by linarith
  -- Split ∫_{-s}^1 = ∫_{-s}^{-1/3} + ∫_{-1/3}^0 + ∫_0^1
  have hsp1 := integral_add_adjacent_intervals
    (hi (-s) (-1 / 3) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
    (hi (-1 / 3) 1 ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
  have hsp2 := integral_add_adjacent_intervals
    (hi (-1 / 3) 0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
    (hi 0 1 ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by norm_num))
  -- Change of variable x = -t on [-s, -1/3] and [-1/3, 0]
  have hchg1 : ∫ x in (-s)..(-1 / 3 : ℝ), x * (1 - x) * w x =
      -(∫ t in (1 / 3 : ℝ)..s, t * (1 + t) * w (-t)) := by
    have := intervalIntegral.integral_comp_neg (a := (1 / 3 : ℝ)) (b := s)
      (f := fun x => x * (1 - x) * w x)
    simp only [show -(1 / 3 : ℝ) = -1 / 3 by ring] at this
    rw [← this]
    have heq : (fun t => -t * (1 - -t) * w (-t)) = (fun t => -(t * (1 + t) * w (-t))) := by
      funext t; ring
    rw [heq, intervalIntegral.integral_neg]
  have hchg2 : ∫ x in (-1 / 3 : ℝ)..0, x * (1 - x) * w x =
      -(∫ t in (0 : ℝ)..(1 / 3 : ℝ), t * (1 + t) * w (-t)) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 3 : ℝ))
      (f := fun x => x * (1 - x) * w x)
    simp only [neg_zero, show -(1 / 3 : ℝ) = -1 / 3 by ring] at this
    rw [← this]
    have heq : (fun t => -t * (1 - -t) * w (-t)) = (fun t => -(t * (1 + t) * w (-t))) := by
      funext t; ring
    rw [heq, intervalIntegral.integral_neg]
  -- Bound the positive part [0, 1]
  have hlb_pos : w₀ * (∫ x in (0 : ℝ)..1, x * (1 - x) ^ 2) +
      τ * (∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x)) ≤
      ∫ x in (0 : ℝ)..1, x * (1 - x) * w x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
                     ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    apply integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      (hi 0 1 ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by norm_num))
    intro x hx
    have hcoeff : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have := mul_le_mul_of_nonneg_left (hpos_w x hx) hcoeff
    linarith
  -- Bound the negative cancellation part [0, 1/3]
  have hub_neg : ∫ t in (0 : ℝ)..(1 / 3 : ℝ), t * (1 + t) * w (-t) ≤
      w₀ * (∫ t in (0 : ℝ)..(1 / 3 : ℝ), t * (1 + t) ^ 2) -
      τ * (∫ t in (0 : ℝ)..(1 / 3 : ℝ), t ^ 2 * (1 + t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 3))
                     ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 3))]
    have hwni : IntervalIntegrable (fun t => t * (1 + t) * w (-t)) volume 0 (1 / 3) := by
      have hc : ContinuousOn (fun t => w (-t)) (Icc 0 (1 / 3)) :=
        hwc.comp continuous_neg.continuousOn (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      have hlin : ContinuousOn (fun t : ℝ => t * (1 + t)) (Icc 0 (1 / 3)) :=
        (continuous_id.mul (continuous_const.add continuous_id)).continuousOn
      exact (hlin.mul hc).intervalIntegrable_of_Icc (by norm_num)
    apply integral_mono_on (by norm_num) hwni ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 3))
    intro t ht
    have hcoeff : 0 ≤ t * (1 + t) := mul_nonneg ht.1 (by linarith [ht.1])
    have := mul_le_mul_of_nonneg_left (hneg_w t ht) hcoeff
    linarith
  -- Bound the tail part [1/3, s] ≤ [1/3, d]
  have hub_tail : ∫ t in (1 / 3 : ℝ)..s, t * (1 + t) * w (-t) ≤
      ∫ t in (1 / 3 : ℝ)..d, t * (1 + t) * Δ t := by
    have hwni : IntervalIntegrable (fun t => t * (1 + t) * w (-t)) volume (1 / 3) s := by
      have hc : ContinuousOn (fun t => w (-t)) (Icc (1 / 3) s) :=
        hwc.comp continuous_neg.continuousOn (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact ((by fun_prop : ContinuousOn (fun t => t * (1 + t)) (Icc (1 / 3) s)).mul hc).intervalIntegrable_of_Icc hs1
    have hΔi1 : IntervalIntegrable (fun t => t * (1 + t) * Δ t) volume (1 / 3) s :=
      ((by fun_prop : ContinuousOn (fun t => t * (1 + t)) (Icc (1 / 3) s)).mul
        (hΔc.mono (Icc_subset_Icc_right hsd))).intervalIntegrable_of_Icc hs1
    have hΔi2 : IntervalIntegrable (fun t => t * (1 + t) * Δ t) volume s d :=
      ((by fun_prop : ContinuousOn (fun t => t * (1 + t)) (Icc s d)).mul
        (hΔc.mono (Icc_subset_Icc_left hs1))).intervalIntegrable_of_Icc hsd
    have hstep1 : ∫ t in (1 / 3 : ℝ)..s, t * (1 + t) * w (-t) ≤
        ∫ t in (1 / 3 : ℝ)..s, t * (1 + t) * Δ t := by
      apply integral_mono_on hs1 hwni hΔi1
      intro t ht
      have hcoeff : 0 ≤ t * (1 + t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
      exact mul_le_mul_of_nonneg_left (htail_w t ht) hcoeff
    have hstep2 : 0 ≤ ∫ t in s..d, t * (1 + t) * Δ t := by
      apply integral_nonneg hsd
      intro t ht
      have hti : t ∈ Icc (1 / 3) d := ⟨hs1.trans ht.1, ht.2⟩
      exact mul_nonneg (mul_nonneg (by linarith [hti.1]) (by linarith [hti.1])) (hΔ_nn t hti)
    have hspΔ := integral_add_adjacent_intervals hΔi1 hΔi2
    linarith
  have hcancel := cancel_pos_integral (B := (1 : ℝ)) (by norm_num)
  have hcancel_n := cancel_neg_integral (B := (1 : ℝ)) (by norm_num)
  simp only [div_one, one_pow] at hcancel hcancel_n
  have htau := equal_level_tau_coeff
  have h1' : ∫ x in (0 : ℝ)..1, x * (1 - x) ^ 2 = ∫ t in (0 : ℝ)..(1 / 3 : ℝ), t * (1 + t) ^ 2 := by
    rw [hcancel, hcancel_n]
  have hw0_eq : w₀ * (∫ x in (0 : ℝ)..1, x * (1 - x) ^ 2) =
      w₀ * (∫ t in (0 : ℝ)..(1 / 3 : ℝ), t * (1 + t) ^ 2) := by rw [h1']
  have htau' : τ * (∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x)) +
      τ * (∫ t in (0 : ℝ)..(1 / 3 : ℝ), t ^ 2 * (1 + t)) = 8 / 81 * τ := by
    rw [← mul_add, htau]; ring
  linarith

/-- Monotonicity of the two-point cap factor in equation (10) of `0thomas-2`:
when `W ≥ 2d`, `f ↦ (1 + f) (W - 2f) / (d - f)²` is nondecreasing on `[a, d)`. -/
theorem cap_width_factor_mono {a d W f₁ f₂ : ℝ}
    (ha : 0 ≤ a) (hW : 2 * d ≤ W) (hf1 : a ≤ f₁) (hf12 : f₁ ≤ f₂) (hf2 : f₂ < d) :
    (1 + f₁) * (W - 2 * f₁) / (d - f₁) ^ 2 ≤
    (1 + f₂) * (W - 2 * f₂) / (d - f₂) ^ 2 := by
  have hd1 : 0 < d - f₁ := by linarith
  have hd2 : 0 < d - f₂ := by linarith
  have heq1 : (1 + f₁) * (W - 2 * f₁) / (d - f₁) ^ 2 =
      (1 + f₁) * ((W - 2 * d) / (d - f₁) ^ 2 + 2 / (d - f₁)) := by
    field_simp [hd1.ne']; ring
  have heq2 : (1 + f₂) * (W - 2 * f₂) / (d - f₂) ^ 2 =
      (1 + f₂) * ((W - 2 * d) / (d - f₂) ^ 2 + 2 / (d - f₂)) := by
    field_simp [hd2.ne']; ring
  rw [heq1, heq2]
  have hf1_nn : 0 ≤ 1 + f₁ := by linarith
  have h1 : 1 + f₁ ≤ 1 + f₂ := by linarith
  have h2 : (W - 2 * d) / (d - f₁) ^ 2 ≤ (W - 2 * d) / (d - f₂) ^ 2 :=
    div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hd2) (by nlinarith)
  have h3 : 2 / (d - f₁) ≤ 2 / (d - f₂) :=
    div_le_div_of_nonneg_left (by norm_num) hd2 (by linarith)
  have hsum_nn : 0 ≤ (W - 2 * d) / (d - f₁) ^ 2 + 2 / (d - f₁) := by
    have : 0 ≤ W - 2 * d := by linarith
    positivity
  exact mul_le_mul h1 (add_le_add h2 h3) hsum_nn (by linarith)

/-! ### 5. Abstract Linear Contradiction Theorem -/

/-- **Finite-Sector Linear Contradiction** (`0thomas-2`, "The linear contradiction" /
"Finite linear certificates"):
if the total moment `M = ∑ s ∈ S, (r s + v s)` equals `0`, every sector satisfies
`v s ≥ ρ s * u s` and `r s ≥ 0`, every `u s ≥ 0`, every `ρ s > c`, and either some
sector has strictly positive remainder `r s > 0` or total denominator `∑ s ∈ S, u s > 0`
(with necessary condition `∑ s ∈ S, (v s - c * u s) ≤ 0`), contradiction! -/
theorem linear_cert_contradiction {ι : Type*} (S : Finset ι)
    (r u v ρ : ι → ℝ) (c : ℝ)
    (hr_nn : ∀ s ∈ S, 0 ≤ r s)
    (hu_nn : ∀ s ∈ S, 0 ≤ u s)
    (hv_ge : ∀ s ∈ S, ρ s * u s ≤ v s)
    (hρ_gt : ∀ s ∈ S, c < ρ s)
    (hnec : ∑ s ∈ S, (r s + (v s - c * u s)) ≤ 0)
    (hpos : (∃ s ∈ S, 0 < r s) ∨ (0 < ∑ s ∈ S, u s)) : False := by
  have hterm_nn : ∀ s ∈ S, 0 ≤ r s + (v s - c * u s) := by
    intro s hs
    have h1 := hr_nn s hs
    have h2 := hv_ge s hs
    have h3 : c * u s ≤ ρ s * u s := mul_le_mul_of_nonneg_right (hρ_gt s hs).le (hu_nn s hs)
    linarith
  have hsum_pos : 0 < ∑ s ∈ S, (r s + (v s - c * u s)) := by
    rcases hpos with ⟨s₀, hs₀, hr₀⟩ | hu_pos
    · exact Finset.sum_pos' hterm_nn ⟨s₀, hs₀, by
        have h2 := hv_ge s₀ hs₀
        have h3 : c * u s₀ ≤ ρ s₀ * u s₀ := mul_le_mul_of_nonneg_right (hρ_gt s₀ hs₀).le (hu_nn s₀ hs₀)
        linarith⟩
    · have : ∃ s₀ ∈ S, 0 < u s₀ := by
        by_contra hno; push Not at hno
        have : ∑ s ∈ S, u s ≤ 0 := Finset.sum_nonpos hno
        linarith
      obtain ⟨s₀, hs₀, hu₀⟩ := this
      exact Finset.sum_pos' hterm_nn ⟨s₀, hs₀, by
        have h1 := hr_nn s₀ hs₀
        have h2 := hv_ge s₀ hs₀
        have h3 : c * u s₀ < ρ s₀ * u s₀ := mul_lt_mul_of_pos_right (hρ_gt s₀ hs₀) hu₀
        linarith⟩
  linarith

/-! ### 6. Predecessor-of-Junction Support Dominance (`h = 5, 6, 7`) -/

/-- Exact validity check of the 2-step planar witness `(1, 0) → (0.66, 0.47) → (0.21, 0.62)`. -/
theorem planar_S2_valid :
    (0.66 : ℝ) ^ 2 + 0.47 ^ 2 ≤ 1 * 0.66 + 0 * 0.47 ∧
    (0.21 : ℝ) ^ 2 + 0.62 ^ 2 ≤ 0.66 * 0.21 + 0.47 * 0.62 := by
  constructor <;> norm_num

/-- **Junction Predecessor Dominance (`h = 6` and `h = 7`)**:
for any `T = (v, tperp)` with `1 ≤ v ≤ v_max` and `tperp ≤ τ_max * v`, and any `0 ≤ J ≤ 13/4`,
`-v + J * tperp < -0.21 + 0.62 * J` (dominated by the 2-step planar point `(0.21, 0.62) ∈ S₂(R)`!). -/
theorem junction_S2_dominates_h6 {v tperp J : ℝ}
    (hv1 : 1 ≤ v) (hv2 : v ≤ 1.326) (ht : tperp ≤ 0.577 * v)
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 13 / 4) :
    -v + J * tperp < -0.21 + 0.62 * J := by
  have h1 : -v + J * tperp ≤ v * (-1 + 0.577 * J) := by nlinarith
  have hv_lin : v * (-1 + 0.577 * J) ≤
      max (1 * (-1 + 0.577 * J)) (1.326 * (-1 + 0.577 * J)) := by
    by_cases hs : 0 ≤ -1 + 0.577 * J
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have hlt1 : 1 * (-1 + 0.577 * J) < -0.21 + 0.62 * J := by linarith
  have hlt2 : 1.326 * (-1 + 0.577 * J) < -0.21 + 0.62 * J := by nlinarith
  exact h1.trans_lt (hv_lin.trans_lt (max_lt hlt1 hlt2))

theorem junction_S2_dominates_h7 {v tperp J : ℝ}
    (hv1 : 1 ≤ v) (hv2 : v ≤ 1.380) (ht : tperp ≤ 0.704 * v)
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ 13 / 4) :
    -v + J * tperp < -0.21 + 0.62 * J := by
  have h1 : -v + J * tperp ≤ v * (-1 + 0.704 * J) := by nlinarith
  have hv_lin : v * (-1 + 0.704 * J) ≤
      max (1 * (-1 + 0.704 * J)) (1.380 * (-1 + 0.704 * J)) := by
    by_cases hs : 0 ≤ -1 + 0.704 * J
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have hlt1 : 1 * (-1 + 0.704 * J) < -0.21 + 0.62 * J := by linarith
  have hlt2 : 1.380 * (-1 + 0.704 * J) < -0.21 + 0.62 * J := by nlinarith
  exact h1.trans_lt (hv_lin.trans_lt (max_lt hlt1 hlt2))

/-- **Junction Predecessor Dominance (`h = 5`, `S₁(R)`)**:
for any `v ≥ 1` and `tperp ≤ 1/2`, `-v + J * tperp ≤ (-1 + √(1 + J²)) / 2` (the exact 1-step
support of `S₁(R)` in direction `(-1, J)`!). -/
theorem junction_S1_dominates_h5 {v tperp J : ℝ}
    (hv1 : 1 ≤ v) (ht : tperp ≤ 1 / 2) (hJ0 : 0 ≤ J) :
    -v + J * tperp ≤ (-1 + Real.sqrt (1 + J ^ 2)) / 2 := by
  have h1 : -v + J * tperp ≤ -1 + J / 2 := by nlinarith
  have h2 : J - 1 ≤ Real.sqrt (1 + J ^ 2) := by
    by_cases hj : J - 1 ≤ 0
    · exact hj.trans (Real.sqrt_nonneg _)
    · push Not at hj
      exact Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

end Lean13.LayerCert

#print axioms Lean13.LayerCert.cancel_pos_integral
#print axioms Lean13.LayerCert.cancel_neg_integral
#print axioms Lean13.LayerCert.short_extent_surplus_pos
#print axioms Lean13.LayerCert.short_extent_mono_B
#print axioms Lean13.LayerCert.short_extent_layer_pos
#print axioms Lean13.LayerCert.bern4_integral_exact
#print axioms Lean13.LayerCert.atom_bern2_sound
#print axioms Lean13.LayerCert.join_cuts
#print axioms Lean13.LayerCert.equal_level_tau_coeff
#print axioms Lean13.LayerCert.equal_level_layer_bound
#print axioms Lean13.LayerCert.cap_width_factor_mono
#print axioms Lean13.LayerCert.linear_cert_contradiction
#print axioms Lean13.LayerCert.junction_S2_dominates_h6
#print axioms Lean13.LayerCert.junction_S2_dominates_h7
#print axioms Lean13.LayerCert.junction_S1_dominates_h5
