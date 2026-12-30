import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic

/-!
# Backward Transfer, Extremal Path Sums, Chebyshev Balls, and Arc Bounds

Formalizes Section "Common support lemmas" of `0thomas-2`:
1. One-step ball characterization `canStep X Y ↔ ‖2 • Y - X‖ ≤ ‖X‖`.
2. Cosine-power support bound (1): `⟨N, Q⟩ ≤ ‖N‖ ‖P‖ cos^{j+1}(∠(N, P) / (j+1))` for `Walk j P Q`.
3. Backward transfer inequality (2) and first-step cap `A ‖V₁‖ - z ⟨R, V₁⟩ ≤ A² / (4z)`.
4. Exact rational verification of the entire extremal sum table for lengths 2..7
   (`L2_1`, `L3_1`, `L4_1..3`, `L5_1..3`, `L6_1..2`, `L7_1`, `L7_2`, `L7_3_pred`),
   the "any 1/2/3 distinct positions" bounds, and the two-arm forcing theorems
   (`(6,5) ⇒ > 0.253`, `(7,4) ⇒ > 0.3265`, `(h, ≤3) ⇒ ≥ 1/3`).
5. Chebyshev containing balls (3)–(4) via completed-square elimination and Cassini identity.
6. Universal trigonometric arc bound (7): `cos(bu) ≥ b cos^b(u) - (b - 1)` for all `b : ℕ`
   and `u ∈ [0, π / (2b)]`, with its geometric corollary for `Walk b P Q`.
-/

noncomputable section
namespace Lean13.Support

open Real InnerProductGeometry Set

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Blocking step condition relative to the volume centroid `0`: `‖Y‖² ≤ ⟨X, Y⟩`. -/
def canStep (X Y : E3) : Prop :=
  ‖Y‖ ^ 2 ≤ inner ℝ X Y

theorem canStep_refl (X : E3) : canStep X X := by
  simp [canStep]

/-- One-step ball characterization: `canStep X Y ↔ ‖2 • Y - X‖ ≤ ‖X‖`. -/
theorem canStep_iff_ball (X Y : E3) : canStep X Y ↔ ‖(2 : ℝ) • Y - X‖ ≤ ‖X‖ := by
  unfold canStep
  have hsq : ‖(2 : ℝ) • Y - X‖ ^ 2 = 4 * ‖Y‖ ^ 2 - 4 * inner ℝ X Y + ‖X‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      real_inner_smul_left, real_inner_comm Y X]
    ring
  constructor
  · intro h
    exact le_of_sq_le_sq (by linarith) (norm_nonneg X)
  · intro h
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith

/-- One-step closed ball form: `canStep X Y ↔ ‖Y - (1/2) • X‖ ≤ ‖X‖ / 2`. -/
theorem canStep_iff_half_ball (X Y : E3) : canStep X Y ↔ ‖Y - (1 / 2 : ℝ) • X‖ ≤ ‖X‖ / 2 := by
  rw [canStep_iff_ball]
  have heq : (2 : ℝ) • Y - X = (2 : ℝ) • (Y - (1 / 2 : ℝ) • X) := by
    rw [smul_sub, smul_smul]; norm_num
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

theorem canStep_zero_right (X : E3) : canStep X 0 := by
  simp [canStep]

theorem canStep_inner_nonneg {X Y : E3} (h : canStep X Y) : 0 ≤ inner ℝ X Y :=
  (sq_nonneg ‖Y‖).trans h

theorem canStep_norm_le {X Y : E3} (h : canStep X Y) : ‖Y‖ ≤ ‖X‖ := by
  have h1 : ‖Y‖ ^ 2 ≤ ‖X‖ * ‖Y‖ := h.trans (real_inner_le_norm X Y)
  by_cases hy : ‖Y‖ = 0
  · rw [hy]; exact norm_nonneg X
  · have hyp : 0 < ‖Y‖ := lt_of_le_of_ne (norm_nonneg Y) (Ne.symm hy)
    nlinarith

theorem canStep_norm_le_mul_cos {X Y : E3} (h : canStep X Y) :
    ‖Y‖ ≤ ‖X‖ * Real.cos (angle X Y) := by
  by_cases hx : X = 0
  · subst hx
    have : ‖Y‖ = 0 := le_antisymm (by simpa using canStep_norm_le h) (norm_nonneg Y)
    simp [this]
  by_cases hy : Y = 0
  · subst hy
    simp only [norm_zero]
    apply mul_nonneg (norm_nonneg X)
    rw [angle_zero_right]
    simp
  have hcos : inner ℝ X Y = ‖X‖ * ‖Y‖ * Real.cos (angle X Y) := by
    rw [cos_angle]
    have hx' : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy' : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    field_simp [hx', hy']
  rw [canStep, hcos] at h
  have hyp : 0 < ‖Y‖ := norm_pos_iff.mpr hy
  nlinarith

theorem canStep_angle_le_pi_div_two {X Y : E3} (h : canStep X Y) (_hx : X ≠ 0) (_hy : Y ≠ 0) :
    angle X Y ≤ π / 2 := by
  have hcos : 0 ≤ Real.cos (angle X Y) := by
    rw [cos_angle]
    exact div_nonneg (canStep_inner_nonneg h) (mul_nonneg (norm_nonneg X) (norm_nonneg Y))
  by_contra hgt
  push Not at hgt
  have hle : angle X Y ≤ π := angle_le_pi X Y
  have hneg : Real.cos (angle X Y) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by
      by_cases heq : angle X Y = π
      · rw [heq, Real.cos_pi] at hcos; linarith
      · exact lt_of_le_of_ne hle heq |> fun hlt => by linarith)
  linarith

/-! ### Backward Transfer Inequality (Equation (2)) -/

/-- Weighted ball identity: for `canStep X Y` and `B ≥ 0`,
`‖Y - B • X‖² + (2B - 1) ‖Y‖² ≤ B² ‖X‖²`. -/
theorem step_ball_weighted {X Y : E3} (h : canStep X Y) (B : ℝ) (hB : 0 ≤ B) :
    ‖Y - B • X‖ ^ 2 + (2 * B - 1) * ‖Y‖ ^ 2 ≤ B ^ 2 * ‖X‖ ^ 2 := by
  have hsq : ‖Y - B • X‖ ^ 2 = ‖Y‖ ^ 2 - 2 * B * inner ℝ X Y + B ^ 2 * ‖X‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB,
      real_inner_smul_right, real_inner_comm Y X]
    ring
  unfold canStep at h
  nlinarith

/-- **Backward Transfer Inequality (Equation (2) of `0thomas-2`)**. -/
theorem backward_transfer {X Y b : E3} {A B : ℝ}
    (hstep : canStep X Y) (_hA : 0 ≤ A) (hB : 1 / 2 < B) :
    A * ‖Y‖ + inner ℝ b Y ≤
      B * (inner ℝ b X + ‖X‖ * Real.sqrt (‖b‖ ^ 2 + A ^ 2 / (2 * B - 1))) := by
  have h2B : 0 < 2 * B - 1 := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hsplit : A * ‖Y‖ + inner ℝ b Y =
      B * inner ℝ b X + (inner ℝ b (Y - B • X) + A * ‖Y‖) := by
    rw [inner_sub_right, real_inner_smul_right]; ring
  rw [hsplit]
  have hcs1 : inner ℝ b (Y - B • X) ≤ ‖b‖ * ‖Y - B • X‖ := real_inner_le_norm b (Y - B • X)
  have hcs2 : ‖b‖ * ‖Y - B • X‖ + (A / Real.sqrt (2 * B - 1)) * (Real.sqrt (2 * B - 1) * ‖Y‖) ≤
      Real.sqrt (‖b‖ ^ 2 + (A / Real.sqrt (2 * B - 1)) ^ 2) *
      Real.sqrt (‖Y - B • X‖ ^ 2 + (Real.sqrt (2 * B - 1) * ‖Y‖) ^ 2) := by
    have hsq_lag :
        (‖b‖ * ‖Y - B • X‖ + (A / Real.sqrt (2 * B - 1)) * (Real.sqrt (2 * B - 1) * ‖Y‖)) ^ 2 ≤
        (‖b‖ ^ 2 + (A / Real.sqrt (2 * B - 1)) ^ 2) *
        (‖Y - B • X‖ ^ 2 + (Real.sqrt (2 * B - 1) * ‖Y‖) ^ 2) := by
      nlinarith [sq_nonneg (‖b‖ * (Real.sqrt (2 * B - 1) * ‖Y‖) -
        (A / Real.sqrt (2 * B - 1)) * ‖Y - B • X‖)]
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hsq_lag
  have hcancel : (A / Real.sqrt (2 * B - 1)) * (Real.sqrt (2 * B - 1) * ‖Y‖) = A * ‖Y‖ := by
    have hne : Real.sqrt (2 * B - 1) ≠ 0 := (Real.sqrt_pos.mpr h2B).ne'
    field_simp [hne]
  have hsq1 : (A / Real.sqrt (2 * B - 1)) ^ 2 = A ^ 2 / (2 * B - 1) := by
    rw [div_pow, Real.sq_sqrt h2B.le]
  have hsq2 : ‖Y - B • X‖ ^ 2 + (Real.sqrt (2 * B - 1) * ‖Y‖) ^ 2 ≤ (B * ‖X‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2B.le]
    have := step_ball_weighted hstep B hB0
    linarith
  have hrt2 : Real.sqrt (‖Y - B • X‖ ^ 2 + (Real.sqrt (2 * B - 1) * ‖Y‖) ^ 2) ≤ B * ‖X‖ :=
    (Real.sqrt_le_iff).mpr ⟨mul_nonneg hB0 (norm_nonneg X), hsq2⟩
  rw [hcancel, hsq1] at hcs2
  have hmul : Real.sqrt (‖b‖ ^ 2 + A ^ 2 / (2 * B - 1)) *
      Real.sqrt (‖Y - B • X‖ ^ 2 + (Real.sqrt (2 * B - 1) * ‖Y‖) ^ 2) ≤
      Real.sqrt (‖b‖ ^ 2 + A ^ 2 / (2 * B - 1)) * (B * ‖X‖) :=
    mul_le_mul_of_nonneg_left hrt2 (Real.sqrt_nonneg _)
  linarith

/-- Backward transfer at the boundary case `A = 0, B = 1/2`. -/
theorem backward_transfer_half {X Y b : E3} (hstep : canStep X Y) :
    inner ℝ b Y ≤ (1 / 2 : ℝ) * (inner ℝ b X + ‖X‖ * ‖b‖) := by
  have hball := (canStep_iff_half_ball X Y).mp hstep
  have hsplit : inner ℝ b Y = (1 / 2 : ℝ) * inner ℝ b X + inner ℝ b (Y - (1 / 2 : ℝ) • X) := by
    rw [inner_sub_right, real_inner_smul_right]; ring
  have hcs : inner ℝ b (Y - (1 / 2 : ℝ) • X) ≤ ‖b‖ * (‖X‖ / 2) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hball (norm_nonneg b))
  linarith

/-- First-step cap: for `canStep R V₁`, `z > 0`, `A ‖V₁‖ - z ⟨R, V₁⟩ ≤ A² / (4z)`. -/
theorem first_step_cap {R V₁ : E3} {A z : ℝ}
    (hstep : canStep R V₁) (hz : 0 < z) :
    A * ‖V₁‖ - z * inner ℝ R V₁ ≤ A ^ 2 / (4 * z) := by
  have h1 : z * ‖V₁‖ ^ 2 ≤ z * inner ℝ R V₁ := mul_le_mul_of_nonneg_left hstep hz.le
  have h2 : A * ‖V₁‖ - z * ‖V₁‖ ^ 2 ≤ A ^ 2 / (4 * z) := by
    have : A ^ 2 / (4 * z) - (A * ‖V₁‖ - z * ‖V₁‖ ^ 2) = (2 * z * ‖V₁‖ - A) ^ 2 / (4 * z) := by
      field_simp [hz.ne']; ring
    have hnn : 0 ≤ (2 * z * ‖V₁‖ - A) ^ 2 / (4 * z) := by positivity
    linarith
  linarith

/-- Scalar backward transfer tracking `A²` directly (no square roots in rational checks!). -/
theorem transfer_step_sq {R X Y : E3} (hR : ‖R‖ = 1) (hstep : canStep X Y)
    {A2 c B : ℝ} (hA2 : 0 ≤ A2) (hB : 1 / 2 < B) :
    Real.sqrt A2 * ‖Y‖ - c * inner ℝ R Y ≤
      Real.sqrt (B ^ 2 * (c ^ 2 + A2 / (2 * B - 1))) * ‖X‖ - (B * c) * inner ℝ R X := by
  have h := backward_transfer (b := (-c) • R) hstep (Real.sqrt_nonneg A2) hB
  simp only [real_inner_smul_left, norm_smul, hR, mul_one, Real.norm_eq_abs,
    Real.sq_sqrt hA2, sq_abs, neg_sq] at h
  have hB0 : 0 ≤ B := by linarith
  have hmul_rt : B * Real.sqrt (c ^ 2 + A2 / (2 * B - 1)) =
      Real.sqrt (B ^ 2 * (c ^ 2 + A2 / (2 * B - 1))) := by
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB0]
  rw [show B * (-c * inner ℝ R X + ‖X‖ * Real.sqrt (c ^ 2 + A2 / (2 * B - 1))) =
      B * Real.sqrt (c ^ 2 + A2 / (2 * B - 1)) * ‖X‖ - (B * c) * inner ℝ R X by ring,
    hmul_rt] at h
  linarith

theorem transfer_step_zero {R X Y : E3} (hR : ‖R‖ = 1) (hstep : canStep X Y)
    {c : ℝ} (hc : 0 ≤ c) :
    -c * inner ℝ R Y ≤
      Real.sqrt ((c / 2) ^ 2) * ‖X‖ - (c / 2) * inner ℝ R X := by
  have h := backward_transfer_half (b := (-c) • R) hstep
  simp only [real_inner_smul_left, norm_smul, hR, mul_one, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg hc] at h
  rw [Real.sqrt_sq (by linarith : 0 ≤ c / 2)]
  linarith

theorem finish_step_sq {R V₁ : E3} {A2 c : ℝ}
    (hstep : canStep R V₁) (hA2 : 0 ≤ A2) (hc : 0 < c) :
    Real.sqrt A2 * ‖V₁‖ - c * inner ℝ R V₁ ≤ A2 / (4 * c) := by
  have h := first_step_cap (A := Real.sqrt A2) hstep hc
  rw [Real.sq_sqrt hA2] at h; exact h

/-! ### Blocking Walks & Cosine-Power Support Bound (Equation (1)) -/

/-- Forward walk of length `n` along blocking edges. -/
inductive Walk : ℕ → E3 → E3 → Prop
  | nil {X} : Walk 0 X X
  | cons {k X Y Z} (edge : canStep X Y) (tail : Walk k Y Z) : Walk (k + 1) X Z

theorem Walk.pad {n : ℕ} {X Y : E3} (w : Walk n X Y) {m : ℕ} (le : n ≤ m) : Walk m X Y := by
  induction m, le using Nat.le_induction with
  | base => exact w
  | succ m _ ih => exact .cons (canStep_refl X) ih

theorem Walk.append {n m : ℕ} {X Y Z : E3} (w1 : Walk n X Y) (w2 : Walk m Y Z) :
    Walk (n + m) X Z := by
  induction w1 with
  | nil => simpa using w2
  | cons e _ ih => exact (ih w2).cons e |> fun h => by rwa [Nat.succ_add]

theorem Walk.norm_le {n : ℕ} {X Y : E3} (w : Walk n X Y) : ‖Y‖ ≤ ‖X‖ := by
  induction w with
  | nil => rfl
  | cons e _ ih => exact ih.trans (canStep_norm_le e)

/-- Triangle inequality for unoriented angles in `E3`. -/
private lemma angle_triangle_e3 (X Y Z : E3) : angle X Z ≤ angle X Y + angle Y Z := by
  by_cases hX : X = 0
  · subst hX; rw [angle_zero_left, angle_zero_left]; linarith [angle_nonneg Y Z]
  by_cases hY : Y = 0
  · subst hY; rw [angle_zero_right, angle_zero_left]; linarith [angle_le_pi X Z]
  by_cases hZ : Z = 0
  · subst hZ; rw [angle_zero_right, angle_zero_right]; linarith [angle_nonneg X Y]
  by_cases hge : π ≤ angle X Y + angle Y Z
  · exact (angle_le_pi X Z).trans hge
  have hlt : angle X Y + angle Y Z < π := not_le.mp hge
  let x : E3 := ‖X‖⁻¹ • X
  let y : E3 := ‖Y‖⁻¹ • Y
  let z : E3 := ‖Z‖⁻¹ • Z
  have hx1 : ‖x‖ = 1 := by
    simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX)]
  have hy1 : ‖y‖ = 1 := by
    simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hY)]
  have hz1 : ‖z‖ = 1 := by
    simp [z, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hZ)]
  have hxy : inner ℝ x y = Real.cos (angle X Y) := by
    simp only [x, y, real_inner_smul_left, real_inner_smul_right, cos_angle]
    field_simp [norm_ne_zero_iff.mpr hX, norm_ne_zero_iff.mpr hY]
  have hzy : inner ℝ z y = Real.cos (angle Y Z) := by
    simp only [z, y, real_inner_smul_left, real_inner_smul_right, cos_angle, real_inner_comm Z Y]
    field_simp [norm_ne_zero_iff.mpr hZ, norm_ne_zero_iff.mpr hY]
  have hxz : inner ℝ x z = Real.cos (angle X Z) := by
    simp only [x, z, real_inner_smul_left, real_inner_smul_right, cos_angle]
    field_simp [norm_ne_zero_iff.mpr hX, norm_ne_zero_iff.mpr hZ]
  let u : E3 := x - inner ℝ x y • y
  let v : E3 := z - inner ℝ z y • y
  have hyy : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy1]; norm_num
  have hu_sq : ‖u‖ ^ 2 = Real.sin (angle X Y) ^ 2 := by
    rw [show ‖u‖ ^ 2 = inner ℝ u u from (real_inner_self_eq_norm_sq u).symm]
    simp only [u, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs, hx1, hy1, mul_one,
      real_inner_comm x y, hxy]
    linarith [Real.sin_sq_add_cos_sq (angle X Y)]
  have hv_sq : ‖v‖ ^ 2 = Real.sin (angle Y Z) ^ 2 := by
    rw [show ‖v‖ ^ 2 = inner ℝ v v from (real_inner_self_eq_norm_sq v).symm]
    simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs, hz1, hy1, mul_one,
      real_inner_comm z y, hzy]
    linarith [Real.sin_sq_add_cos_sq (angle Y Z)]
  have hsin1 : 0 ≤ Real.sin (angle X Y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg X Y) (angle_le_pi X Y)
  have hsin2 : 0 ≤ Real.sin (angle Y Z) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg Y Z) (angle_le_pi Y Z)
  have hu_norm : ‖u‖ = Real.sin (angle X Y) := by nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = Real.sin (angle Y Z) := by nlinarith [norm_nonneg v]
  have hdot_uv : inner ℝ u v = inner ℝ x z - inner ℝ x y * inner ℝ z y := by
    simp only [u, v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y z, hyy]
    ring
  have hcs : -(‖u‖ * ‖v‖) ≤ inner ℝ u v := by
    have h := real_inner_le_norm (-u) v
    rw [inner_neg_left, norm_neg] at h
    linarith
  have hcos_ge : Real.cos (angle X Y + angle Y Z) ≤ Real.cos (angle X Z) := by
    rw [Real.cos_add, ← hxy, ← hzy, ← hxz]
    rw [hu_norm, hv_norm, hdot_uv] at hcs
    linarith
  by_contra hgt
  push Not at hgt
  have hstrict : Real.cos (angle X Z) < Real.cos (angle X Y + angle Y Z) :=
    Real.strictAntiOn_cos
      ⟨add_nonneg (angle_nonneg X Y) (angle_nonneg Y Z), hlt.le⟩
      ⟨angle_nonneg X Z, angle_le_pi X Z⟩ hgt
  linarith

/-- Concavity of `log ∘ cos` on `(-π/2, π/2)`. -/
theorem log_cos_concaveOn : ConcaveOn ℝ (Ioo (-(π / 2)) (π / 2)) (fun x => Real.log (Real.cos x)) := by
  let f : ℝ → ℝ := fun x => Real.log (Real.cos x)
  have hd : ∀ x ∈ Ioo (-(π / 2)) (π / 2), HasDerivAt f (-Real.tan x) x := by
    intro x hx
    have hpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
    exact ((Real.hasDerivAt_cos x).log hpos.ne').congr_deriv (by
      rw [Real.tan_eq_sin_div_cos]; ring)
  have hseg : ∀ {x y a b : ℝ}, x ∈ Ioo (-(π / 2)) (π / 2) → y ∈ Ioo (-(π / 2)) (π / 2) →
      x ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 → a * f x + b * f y ≤ f (a * x + b * y) := by
    intro x y a b hx hy hxy ha hb hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1]
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simp [ha1, hb0]
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    by_cases heq : x = y
    · subst heq
      rw [show a * x + b * x = x by rw [← add_mul, hab, one_mul],
          show a * f x + b * f x = f x by rw [← add_mul, hab, one_mul]]
    have hlt : x < y := lt_of_le_of_ne hxy heq
    let z := a * x + b * y
    have hxz : x < z := by
      dsimp [z]
      have : x = a * x + b * x := by rw [← add_mul, hab, one_mul]
      nlinarith
    have hzy : z < y := by
      dsimp [z]
      have : y = a * y + b * y := by rw [← add_mul, hab, one_mul]
      nlinarith
    have hmem_sub : ∀ {p q : ℝ}, x ≤ p → q ≤ y → Icc p q ⊆ Ioo (-(π / 2)) (π / 2) :=
      fun hp hq t ht => ⟨lt_of_lt_of_le hx.1 (hp.trans ht.1), lt_of_le_of_lt (ht.2.trans hq) hy.2⟩
    obtain ⟨c₁, hc₁, hm₁⟩ := exists_deriv_eq_slope f hxz
      (fun t ht => (hd t (hmem_sub le_rfl hzy.le ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hmem_sub le_rfl hzy.le (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
    obtain ⟨c₂, hc₂, hm₂⟩ := exists_deriv_eq_slope f hzy
      (fun t ht => (hd t (hmem_sub hxz.le le_rfl ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hmem_sub hxz.le le_rfl (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
    have hc₁_mem : c₁ ∈ Ioo (-(π / 2)) (π / 2) := hmem_sub le_rfl hzy.le (Ioo_subset_Icc_self hc₁)
    have hc₂_mem : c₂ ∈ Ioo (-(π / 2)) (π / 2) := hmem_sub hxz.le le_rfl (Ioo_subset_Icc_self hc₂)
    rw [(hd c₁ hc₁_mem).deriv] at hm₁
    rw [(hd c₂ hc₂_mem).deriv] at hm₂
    have hslope : (f y - f z) / (y - z) ≤ (f z - f x) / (z - x) := by
      rw [← hm₁, ← hm₂]
      exact neg_le_neg (Real.strictMonoOn_tan.monotoneOn hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1).le)
    rw [div_le_div_iff₀ (sub_pos.mpr hzy) (sub_pos.mpr hxz)] at hslope
    have hdz1 : z - x = b * (y - x) := by dsimp [z]; rw [show a = 1 - b by linarith]; ring
    have hdz2 : y - z = a * (y - x) := by dsimp [z]; rw [show b = 1 - a by linarith]; ring
    rw [hdz1, hdz2] at hslope
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have hfac : (y - x) * (a * f x + b * f y - f z) ≤ 0 := by
      have hid : (y - x) * (a * f x + b * f y - f z) =
          (f y - f z) * (b * (y - x)) - (f z - f x) * (a * (y - x)) := by
        rw [show a = 1 - b by linarith]; ring
      linarith
    have := nonpos_of_mul_nonpos_right hfac hyx
    linarith
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hseg hx hy hxy ha hb hab
  · have := hseg hy hx hyx hb ha (by linarith)
    simpa [add_comm] using this

/-- Jensen inequality for `cos`: for `k ≥ 1`, `αᵢ ∈ [0, π/2)`,
`∏ cos αᵢ ≤ (cos ((∑ αᵢ) / k))^k`. -/
theorem prod_cos_le_cos_avg {k : ℕ} (hk : 0 < k) (α : Fin k → ℝ)
    (hmem : ∀ i, 0 ≤ α i ∧ α i < π / 2) :
    ∏ i, Real.cos (α i) ≤ Real.cos ((∑ i, α i) / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcos_pos : ∀ i, 0 < Real.cos (α i) := fun i =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hmem i).1, Real.pi_pos], (hmem i).2⟩
  have havg_mem : (∑ i, α i) / k ∈ Ioo (-(π / 2)) (π / 2) := by
    constructor
    · have : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => (hmem i).1
      linarith [div_nonneg this hk_pos.le, Real.pi_pos]
    · rw [div_lt_iff₀ hk_pos]
      have : ∑ i : Fin k, α i < ∑ _i : Fin k, (π / 2) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i _ => (hmem i).2
      simpa [mul_comm] using this
  have havg_pos : 0 < Real.cos ((∑ i, α i) / k) := Real.cos_pos_of_mem_Ioo havg_mem
  have hjensen := log_cos_concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin k => (1 : ℝ) / k) (p := α)
    (fun _ _ => by positivity)
    (by simp [hk_pos.ne'])
    (fun i _ => ⟨by linarith [(hmem i).1, Real.pi_pos], (hmem i).2⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum, one_div] at hjensen
  have hlog_sum : (∑ i : Fin k, Real.log (Real.cos (α i))) =
      Real.log (∏ i : Fin k, Real.cos (α i)) :=
    (Real.log_prod fun i _ => (hcos_pos i).ne').symm
  have hmul := mul_le_mul_of_nonneg_left hjensen hk_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul, hlog_sum,
    show (k : ℝ) * Real.log (Real.cos ((k : ℝ)⁻¹ * ∑ i, α i)) =
      Real.log (Real.cos ((∑ i, α i) / k) ^ k) by
        rw [Real.log_pow, div_eq_inv_mul]] at hmul
  exact (Real.log_le_log_iff (Finset.prod_pos fun i _ => hcos_pos i) (pow_pos havg_pos k)).mp hmul

/-- **Cosine-Power Support Bound (Equation (1) of `0thomas-2`)**:
for any `j`-step blocking walk from `P` to `Q` and any normal `N`,
`⟨N, Q⟩ ≤ ‖N‖ ‖P‖ cos^{j+1}(∠(N, P) / (j + 1))`. -/
theorem walk_cos_bound {j : ℕ} {P Q N : E3} (w : Walk j P Q) :
    inner ℝ N Q ≤ ‖N‖ * ‖P‖ * Real.cos (angle N P / (j + 1 : ℝ)) ^ (j + 1) := by
  cases j with
  | zero =>
    cases w
    simp only [Nat.cast_zero, zero_add, div_one, pow_one]
    by_cases hN : N = 0
    · simp [hN]
    by_cases hP : P = 0
    · simp [hP]
    rw [cos_angle]
    have hN' : ‖N‖ ≠ 0 := norm_ne_zero_iff.mpr hN
    have hP' : ‖P‖ ≠ 0 := norm_ne_zero_iff.mpr hP
    field_simp [hN', hP']; rfl
  | succ m =>
    have hang_mem : 0 ≤ angle N P / ((m + 1 : ℕ) + 1 : ℝ) ∧
        angle N P / ((m + 1 : ℕ) + 1 : ℝ) ≤ π / 2 := by
      constructor
      · exact div_nonneg (angle_nonneg N P) (by positivity)
      · have hj1 : (2 : ℝ) ≤ ((m + 1 : ℕ) + 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [angle_le_pi N P, Real.pi_pos]
    have hstep_cos : ∀ {k : ℕ} {A B : E3}, Walk k A B → A ≠ 0 → B ≠ 0 →
        ∃ (α : Fin k → ℝ), (∀ i, 0 ≤ α i ∧ α i ≤ π / 2) ∧
          angle A B ≤ ∑ i, α i ∧ ‖B‖ ≤ ‖A‖ * ∏ i, Real.cos (α i) := by
      intro k A B wk
      induction wk with
      | nil =>
        intro hA _
        exact ⟨Fin.elim0, fun i => i.elim0, by simp [angle_self hA], by simp⟩
      | @cons r X Y Z edge tail ih =>
        intro hX hZ
        have hY : Y ≠ 0 := by
          intro hy; subst hy
          have : Z = 0 := norm_eq_zero.mp (le_antisymm (by simpa using tail.norm_le) (norm_nonneg Z))
          exact hZ this
        obtain ⟨β, hβ, hβang, hβnorm⟩ := ih hY hZ
        let α : Fin (r + 1) → ℝ := Fin.cons (angle X Y) β
        refine ⟨α, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact ⟨angle_nonneg X Y, canStep_angle_le_pi_div_two edge hX hY⟩
          · intro j; exact hβ j
        · rw [Fin.sum_univ_succ]; simp only [α, Fin.cons_zero, Fin.cons_succ]
          linarith [angle_triangle_e3 X Y Z, hβang]
        · rw [Fin.prod_univ_succ]
          have h1 := canStep_norm_le_mul_cos edge
          have h2 : 0 ≤ ∏ i, Real.cos (β i) := Finset.prod_nonneg fun i _ =>
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hβ i).1, Real.pi_pos], (hβ i).2⟩
          calc ‖Z‖ ≤ ‖Y‖ * ∏ i, Real.cos (β i) := hβnorm
            _ ≤ (‖X‖ * Real.cos (angle X Y)) * ∏ i, Real.cos (β i) :=
              mul_le_mul_of_nonneg_right h1 h2
            _ = ‖X‖ * (Real.cos (angle X Y) * ∏ i, Real.cos (β i)) := by ring
    by_cases hle0 : inner ℝ N Q ≤ 0
    · refine hle0.trans (mul_nonneg (mul_nonneg (norm_nonneg N) (norm_nonneg P)) ?_)
      apply pow_nonneg
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hang_mem.1, Real.pi_pos], hang_mem.2⟩
    push Not at hle0
    have hN : N ≠ 0 := by intro h; simp [h] at hle0
    have hQ : Q ≠ 0 := by intro h; simp [h] at hle0
    have hP : P ≠ 0 := by
      intro hp; subst hp
      have : Q = 0 := norm_eq_zero.mp (le_antisymm (by simpa using w.norm_le) (norm_nonneg Q))
      exact hQ this
    obtain ⟨β, hβ, hβang, hβnorm⟩ := hstep_cos w hP hQ
    let α : Fin (m + 2) → ℝ := Fin.cons (angle N Q) β
    by_cases hNQ : angle N Q < π / 2
    · by_cases hall : ∀ i : Fin (m + 1), β i < π / 2
      · have hα_mem : ∀ i, 0 ≤ α i ∧ α i < π / 2 := by
          intro i; refine Fin.cases ⟨angle_nonneg N Q, hNQ⟩ (fun j => ⟨(hβ j).1, hall j⟩) i
        have hsum_ge : angle N P ≤ ∑ i, α i := by
          rw [Fin.sum_univ_succ]; simp only [α, Fin.cons_zero, Fin.cons_succ]
          have htri := angle_triangle_e3 N Q P
          rw [angle_comm Q P] at htri
          linarith
        have hprod_le : Real.cos (angle N Q) * ∏ i, Real.cos (β i) ≤
            Real.cos (angle N P / ((m + 1 : ℕ) + 1 : ℝ)) ^ (m + 1 + 1) := by
          have hcons_prod : Real.cos (angle N Q) * ∏ i, Real.cos (β i) = ∏ i, Real.cos (α i) := by
            symm
            rw [Fin.prod_univ_succ (f := fun i => Real.cos (α i))]
            rfl
          have hcast : ((m + 1 : ℕ) + 1 : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
          have hnat : m + 1 + 1 = m + 2 := rfl
          rw [hcast, hnat]
          calc Real.cos (angle N Q) * ∏ i, Real.cos (β i)
              = ∏ i, Real.cos (α i) := hcons_prod
            _ ≤ Real.cos ((∑ i, α i) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2) :=
                prod_cos_le_cos_avg (by omega) α hα_mem
            _ ≤ Real.cos (angle N P / ((m + 2 : ℕ) : ℝ)) ^ (m + 2) := by
                have hsum_lt : (∑ i, α i) / ((m + 2 : ℕ) : ℝ) < π / 2 := by
                  rw [div_lt_iff₀ (by positivity)]
                  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨0⟩)
                    fun i _ => (hα_mem i).2
                  simpa [mul_comm] using this
                have havg_nn : 0 ≤ (∑ i, α i) / ((m + 2 : ℕ) : ℝ) :=
                  div_nonneg (Finset.sum_nonneg fun i _ => (hα_mem i).1) (by positivity)
                have hpi2 : π / 2 ≤ π := by linarith [Real.pi_pos]
                have hnp_nn : 0 ≤ angle N P / ((m + 2 : ℕ) : ℝ) := by rw [← hcast]; exact hang_mem.1
                have hnp_le : angle N P / ((m + 2 : ℕ) : ℝ) ≤ π :=
                  le_trans (by rw [← hcast]; exact hang_mem.2) hpi2
                apply pow_le_pow_left₀
                · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hsum_lt.le⟩
                · exact Real.strictAntiOn_cos.antitoneOn
                    ⟨hnp_nn, hnp_le⟩
                    ⟨havg_nn, hsum_lt.le.trans hpi2⟩
                    (div_le_div_of_nonneg_right hsum_ge (by positivity))
        have hcos_eq : inner ℝ N Q = ‖N‖ * ‖Q‖ * Real.cos (angle N Q) := by
          rw [cos_angle]
          field_simp [norm_ne_zero_iff.mpr hN, norm_ne_zero_iff.mpr hQ]
        have hcosNQ_nn : 0 ≤ Real.cos (angle N Q) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [angle_nonneg N Q, Real.pi_pos], hNQ.le⟩
        calc inner ℝ N Q = ‖N‖ * ‖Q‖ * Real.cos (angle N Q) := hcos_eq
          _ ≤ ‖N‖ * (‖P‖ * ∏ i, Real.cos (β i)) * Real.cos (angle N Q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβnorm (norm_nonneg N)) hcosNQ_nn
          _ = ‖N‖ * ‖P‖ * (Real.cos (angle N Q) * ∏ i, Real.cos (β i)) := by ring
          _ ≤ ‖N‖ * ‖P‖ * Real.cos (angle N P / ((m + 1 : ℕ) + 1 : ℝ)) ^ (m + 1 + 1) :=
            mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (norm_nonneg N) (norm_nonneg P))
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have heq : β i₀ = π / 2 := le_antisymm (hβ i₀).2 hi₀
        have hp0 : ∏ i, Real.cos (β i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [heq, Real.cos_pi_div_two])
        rw [hp0, mul_zero] at hβnorm
        have : Q = 0 := norm_eq_zero.mp (le_antisymm hβnorm (norm_nonneg Q))
        exact (hQ this).elim
    · have hcos_np : Real.cos (angle N Q) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hNQ)
          ((angle_le_pi N Q).trans (by linarith [Real.pi_pos]))
      have : inner ℝ N Q ≤ 0 := by
        have hcos_eq : inner ℝ N Q = ‖N‖ * ‖Q‖ * Real.cos (angle N Q) := by
          rw [cos_angle]; field_simp [norm_ne_zero_iff.mpr hN, norm_ne_zero_iff.mpr hQ]
        rw [hcos_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg N) (norm_nonneg Q)) hcos_np
      linarith

/-! ### Exact Rational Extremal Sum Table (Lengths 2..7) -/

/-- Exact backward-transfer verifier on a concrete finite sequence `v 0, v 1, ..., v k`. -/
private lemma step_last1 {R X Y : E3} (hR : ‖R‖ = 1) (h : canStep X Y) :
    -inner ℝ R Y ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) * ‖X‖ - (1 / 2 : ℝ) * inner ℝ R X := by
  simpa using transfer_step_zero hR h (c := 1) (by norm_num)

private lemma add_last_w {R X : E3} {A2 c w : ℝ} :
    Real.sqrt A2 * ‖X‖ - c * inner ℝ R X + (-inner ℝ R X) * w =
      Real.sqrt A2 * ‖X‖ - (c + w) * inner ℝ R X := by ring

/-- Helper combinator for chaining exact backward-transfer steps via a single `A2` upper bound. -/
private lemma step_relax {R X Y : E3} (hR : ‖R‖ = 1) (hstep : canStep X Y)
    {A2 A2' c B : ℝ} (hA2 : 0 ≤ A2) (hB : 1 / 2 < B)
    (hcheck : B ^ 2 * (c ^ 2 + A2 / (2 * B - 1)) ≤ A2') :
    Real.sqrt A2 * ‖Y‖ - c * inner ℝ R Y ≤
      Real.sqrt A2' * ‖X‖ - (B * c) * inner ℝ R X := by
  have h := transfer_step_sq hR hstep (A2 := A2) (c := c) (B := B) hA2 hB
  have hrt := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcheck) (norm_nonneg X)
  linarith

/-- Length 2, last one: `t₂ ≤ 1/8`. -/
theorem path2_last1 {R V₁ V₂ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) :
    -inner ℝ R V₂ ≤ 1 / 8 := by
  have h1 := step_last1 hR e2
  have h2 := finish_step_sq (A2 := (1/2)^2) (c := 1/2) e1 (by norm_num) (by norm_num)
  linarith [show ((1/2 : ℝ)^2) / (4 * (1/2)) = 1/8 by norm_num]

/-- Length 3, last one: `t₃ ≤ 1/4`. -/
theorem path3_last1 {R V₁ V₂ V₃ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃) :
    -inner ℝ R V₃ ≤ 1 / 4 := by
  have h1 : -inner ℝ R V₃ ≤ Real.sqrt (1/4) * ‖V₂‖ - (1/2) * inner ℝ R V₂ := by
    have := step_last1 hR e3; norm_num at this ⊢; linarith
  have h2 := step_relax hR e2 (A2 := 1/4) (A2' := 1/2) (c := 1/2) (B := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := finish_step_sq (A2 := 1/2) (c := 1/2) e1 (by norm_num) (by norm_num)
  norm_num at h2 h3; linarith

/-- Length 4, last one: `t₄ < 347/1000`. -/
theorem path4_last1 {R V₁ V₂ V₃ V₄ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃) (e4 : canStep V₃ V₄) :
    -inner ℝ R V₄ < 347 / 1000 := by
  have h1 : -inner ℝ R V₄ ≤ Real.sqrt (1/4) * ‖V₃‖ - (1/2) * inner ℝ R V₃ := by
    have := step_last1 hR e4; norm_num at this ⊢; linarith
  have h2 := step_relax hR e3 (A2 := 1/4) (A2' := 42859/100000) (c := 1/2) (B := 81/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e2 (A2 := 42859/100000) (A2' := 1471/2000) (c := 81/200) (B := 131/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := finish_step_sq (A2 := 1471/2000) (c := 10611/20000) e1 (by norm_num) (by norm_num)
  have hb2 : (81/100 : ℝ) * (1/2) = 81/200 := by norm_num
  have hb3 : (131/100 : ℝ) * (81/200) = 10611/20000 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3
  linarith [show (1471/2000 : ℝ) / (4 * (10611/20000)) < 347/1000 by norm_num]

/-- Length 4, last two: `t₃ + t₄ < 568/1000`. -/
theorem path4_last2 {R V₁ V₂ V₃ V₄ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃) (e4 : canStep V₃ V₄) :
    (-inner ℝ R V₃) + (-inner ℝ R V₄) < 568 / 1000 := by
  have h1 : -inner ℝ R V₄ ≤ Real.sqrt (1/4) * ‖V₃‖ - (1/2) * inner ℝ R V₃ := by
    have := step_last1 hR e4; norm_num at this ⊢; linarith
  have h2 := step_relax hR e3 (A2 := 1/4) (A2' := 126007/100000) (c := 3/2) (B := 61/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e2 (A2 := 126007/100000) (A2' := 57603/25000) (c := 183/200) (B := 111/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := finish_step_sq (A2 := 57603/25000) (c := 20313/20000) e1 (by norm_num) (by norm_num)
  have hb2 : (61/100 : ℝ) * (3/2) = 183/200 := by norm_num
  have hb3 : (111/100 : ℝ) * (183/200) = 20313/20000 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3
  linarith [show (57603/25000 : ℝ) / (4 * (20313/20000)) < 568/1000 by norm_num]

/-- Length 4, last three: `t₂ + t₃ + t₄ < 601/1000`. -/
theorem path4_last3 {R V₁ V₂ V₃ V₄ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃) (e4 : canStep V₃ V₄) :
    (-inner ℝ R V₂) + (-inner ℝ R V₃) + (-inner ℝ R V₄) < 601 / 1000 := by
  have h1 : -inner ℝ R V₄ ≤ Real.sqrt (1/4) * ‖V₃‖ - (1/2) * inner ℝ R V₃ := by
    have := step_last1 hR e4; norm_num at this ⊢; linarith
  have h2 := step_relax hR e3 (A2 := 1/4) (A2' := 12667/10000) (c := 3/2) (B := 59/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e2 (A2 := 12667/10000) (A2' := 181261/50000) (c := 377/200) (B := 4/5)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := finish_step_sq (A2 := 181261/50000) (c := 377/250) e1 (by norm_num) (by norm_num)
  have hb2 : (59/100 : ℝ) * (3/2) = 177/200 := by norm_num
  have hb3 : (4/5 : ℝ) * (377/200) = 377/250 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3
  linarith [show (181261/50000 : ℝ) / (4 * (377/250)) < 601/1000 by norm_num]

/-- Length 5, last one: `t₅ ≤ 27/64 < 422/1000` (exact!). -/
theorem path5_last1 {R V₁ V₂ V₃ V₄ V₅ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃)
    (e4 : canStep V₃ V₄) (e5 : canStep V₄ V₅) :
    -inner ℝ R V₅ ≤ 27 / 64 := by
  have h1 : -inner ℝ R V₅ ≤ Real.sqrt (1/4) * ‖V₄‖ - (1/2) * inner ℝ R V₄ := by
    have := step_last1 hR e5; norm_num at this ⊢; linarith
  have h2 := step_relax hR e4 (A2 := 1/4) (A2' := 27/64) (c := 1/2) (B := 3/4)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e3 (A2 := 27/64) (A2' := 9/16) (c := 3/8) (B := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_relax hR e2 (A2 := 9/16) (A2' := 243/256) (c := 3/8) (B := 3/2)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := finish_step_sq (A2 := 243/256) (c := 9/16) e1 (by norm_num) (by norm_num)
  have hb2 : (3/4 : ℝ) * (1/2) = 3/8 := by norm_num
  have hb3 : (1 : ℝ) * (3/8) = 3/8 := by norm_num
  have hb4 : (3/2 : ℝ) * (3/8) = 9/16 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4
  linarith [show (243/256 : ℝ) / (4 * (9/16)) = 27/64 by norm_num]

/-- Length 5, last two: `t₄ + t₅ < 747/1000`. -/
theorem path5_last2 {R V₁ V₂ V₃ V₄ V₅ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃)
    (e4 : canStep V₃ V₄) (e5 : canStep V₄ V₅) :
    (-inner ℝ R V₄) + (-inner ℝ R V₅) < 747 / 1000 := by
  have h1 : -inner ℝ R V₅ ≤ Real.sqrt (1/4) * ‖V₄‖ - (1/2) * inner ℝ R V₄ := by
    have := step_last1 hR e5; norm_num at this ⊢; linarith
  have h2 := step_relax hR e4 (A2 := 1/4) (A2' := 12667/10000) (c := 3/2) (B := 59/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e3 (A2 := 12667/10000) (A2' := 47431/25000) (c := 177/200) (B := 22/25)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_relax hR e2 (A2 := 47431/25000) (A2' := 160399/50000) (c := 1947/2500) (B := 69/50)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := finish_step_sq (A2 := 160399/50000) (c := 134343/125000) e1 (by norm_num) (by norm_num)
  have hb2 : (59/100 : ℝ) * (3/2) = 177/200 := by norm_num
  have hb3 : (22/25 : ℝ) * (177/200) = 1947/2500 := by norm_num
  have hb4 : (69/50 : ℝ) * (1947/2500) = 134343/125000 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4
  linarith [show (160399/50000 : ℝ) / (4 * (134343/125000)) < 747/1000 by norm_num]

/-- Length 5, last three: `t₃ + t₄ + t₅ < 931/1000`. -/
theorem path5_last3 {R V₁ V₂ V₃ V₄ V₅ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃)
    (e4 : canStep V₃ V₄) (e5 : canStep V₄ V₅) :
    (-inner ℝ R V₃) + (-inner ℝ R V₄) + (-inner ℝ R V₅) < 931 / 1000 := by
  have h1 : -inner ℝ R V₅ ≤ Real.sqrt (1/4) * ‖V₄‖ - (1/2) * inner ℝ R V₄ := by
    have := step_last1 hR e5; norm_num at this ⊢; linarith
  have h2 := step_relax hR e4 (A2 := 1/4) (A2' := 6413/5000) (c := 3/2) (B := 29/50)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e3 (A2 := 6413/5000) (A2' := 32719/10000) (c := 187/100) (B := 69/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_relax hR e2 (A2 := 32719/10000) (A2' := 3572/625) (c := 12903/10000) (B := 119/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := finish_step_sq (A2 := 3572/625) (c := 1535457/1000000) e1 (by norm_num) (by norm_num)
  have hb2 : (29/50 : ℝ) * (3/2) = 87/100 := by norm_num
  have hb3 : (69/100 : ℝ) * (187/100) = 12903/10000 := by norm_num
  have hb4 : (119/100 : ℝ) * (12903/10000) = 1535457/1000000 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4
  linarith [show (3572/625 : ℝ) / (4 * (1535457/1000000)) < 931/1000 by norm_num]

/-- Length 6, last one: `t₆ < 482/1000`. -/
theorem path6_last1 {R V₁ V₂ V₃ V₄ V₅ V₆ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃)
    (e4 : canStep V₃ V₄) (e5 : canStep V₄ V₅) (e6 : canStep V₅ V₆) :
    -inner ℝ R V₆ < 482 / 1000 := by
  have h1 : -inner ℝ R V₆ ≤ Real.sqrt (1/4) * ‖V₅‖ - (1/2) * inner ℝ R V₅ := by
    have := step_last1 hR e6; norm_num at this ⊢; linarith
  have h2 := step_relax hR e5 (A2 := 1/4) (A2' := 2121/5000) (c := 1/2) (B := 18/25)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e4 (A2 := 2121/5000) (A2' := 1069/2000) (c := 9/25) (B := 9/10)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_relax hR e3 (A2 := 1069/2000) (A2' := 1681/2500) (c := 81/250) (B := 28/25)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := step_relax hR e2 (A2 := 1681/2500) (A2' := 5667/5000) (c := 1134/3125) (B := 81/50)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := finish_step_sq (A2 := 5667/5000) (c := 45927/78125) e1 (by norm_num) (by norm_num)
  have hb2 : (18/25 : ℝ) * (1/2) = 9/25 := by norm_num
  have hb3 : (9/10 : ℝ) * (9/25) = 81/250 := by norm_num
  have hb4 : (28/25 : ℝ) * (81/250) = 1134/3125 := by norm_num
  have hb5 : (81/50 : ℝ) * (1134/3125) = 45927/78125 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4; rw [hb5] at h5
  linarith [show (5667/5000 : ℝ) / (4 * (45927/78125)) < 482/1000 by norm_num]

/-- Length 6, last two: `t₅ + t₆ < 887/1000`. -/
theorem path6_last2 {R V₁ V₂ V₃ V₄ V₅ V₆ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃)
    (e4 : canStep V₃ V₄) (e5 : canStep V₄ V₅) (e6 : canStep V₅ V₆) :
    (-inner ℝ R V₅) + (-inner ℝ R V₆) < 887 / 1000 := by
  have h1 : -inner ℝ R V₆ ≤ Real.sqrt (1/4) * ‖V₅‖ - (1/2) * inner ℝ R V₅ := by
    have := step_last1 hR e6; norm_num at this ⊢; linarith
  have h2 := step_relax hR e5 (A2 := 1/4) (A2' := 12667/10000) (c := 3/2) (B := 59/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e4 (A2 := 12667/10000) (A2' := 1159/625) (c := 177/200) (B := 81/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_relax hR e3 (A2 := 1159/625) (A2' := 6063/2500) (c := 14337/20000) (B := 21/20)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := step_relax hR e2 (A2 := 6063/2500) (A2' := 41357/10000) (c := 301077/400000) (B := 31/20)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := finish_step_sq (A2 := 41357/10000) (c := 9333387/8000000) e1 (by norm_num) (by norm_num)
  have hb2 : (59/100 : ℝ) * (3/2) = 177/200 := by norm_num
  have hb3 : (81/100 : ℝ) * (177/200) = 14337/20000 := by norm_num
  have hb4 : (21/20 : ℝ) * (14337/20000) = 301077/400000 := by norm_num
  have hb5 : (31/20 : ℝ) * (301077/400000) = 9333387/8000000 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4; rw [hb5] at h5
  linarith [show (41357/10000 : ℝ) / (4 * (9333387/8000000)) < 887/1000 by norm_num]

/-- Length 7, last one: `t₇ < 531/1000`. -/
theorem path7_last1 {R V₁ V₂ V₃ V₄ V₅ V₆ V₇ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃)
    (e4 : canStep V₃ V₄) (e5 : canStep V₄ V₅) (e6 : canStep V₅ V₆) (e7 : canStep V₆ V₇) :
    -inner ℝ R V₇ < 531 / 1000 := by
  have h1 : -inner ℝ R V₇ ≤ Real.sqrt (1/4) * ‖V₆‖ - (1/2) * inner ℝ R V₆ := by
    have := step_last1 hR e7; norm_num at this ⊢; linarith
  have h2 := step_relax hR e6 (A2 := 1/4) (A2' := 85217/200000) (c := 1/2) (B := 71/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e5 (A2 := 85217/200000) (A2' := 265417/500000) (c := 71/200) (B := 17/20)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_relax hR e4 (A2 := 265417/500000) (A2' := 62377/100000) (c := 1207/4000) (B := 101/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := step_relax hR e3 (A2 := 62377/100000) (A2' := 97873/125000) (c := 121907/400000) (B := 61/50)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := step_relax hR e2 (A2 := 97873/125000) (A2' := 169791/125000) (c := 7436327/20000000) (B := 43/25)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := finish_step_sq (A2 := 169791/125000) (c := 319762061/500000000) e1 (by norm_num) (by norm_num)
  have hb2 : (71/100 : ℝ) * (1/2) = 71/200 := by norm_num
  have hb3 : (17/20 : ℝ) * (71/200) = 1207/4000 := by norm_num
  have hb4 : (101/100 : ℝ) * (1207/4000) = 121907/400000 := by norm_num
  have hb5 : (61/50 : ℝ) * (121907/400000) = 7436327/20000000 := by norm_num
  have hb6 : (43/25 : ℝ) * (7436327/20000000) = 319762061/500000000 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4; rw [hb5] at h5; rw [hb6] at h6
  linarith [show (169791/125000 : ℝ) / (4 * (319762061/500000000)) < 531/1000 by norm_num]

/-- Length 7, last two: `t₆ + t₇ < 999/1000`. -/
theorem path7_last2 {R V₁ V₂ V₃ V₄ V₅ V₆ V₇ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃)
    (e4 : canStep V₃ V₄) (e5 : canStep V₄ V₅) (e6 : canStep V₅ V₆) (e7 : canStep V₆ V₇) :
    (-inner ℝ R V₆) + (-inner ℝ R V₇) < 999 / 1000 := by
  have h1 : -inner ℝ R V₇ ≤ Real.sqrt (1/4) * ‖V₆‖ - (1/2) * inner ℝ R V₆ := by
    have := step_last1 hR e7; norm_num at this ⊢; linarith
  have h2 := step_relax hR e6 (A2 := 1/4) (A2' := 6413/5000) (c := 3/2) (B := 29/50)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e5 (A2 := 6413/5000) (A2' := 18571/10000) (c := 87/100) (B := 77/100)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_relax hR e4 (A2 := 18571/10000) (A2' := 22613/10000) (c := 6699/10000) (B := 47/50)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := step_relax hR e3 (A2 := 22613/10000) (A2' := 28249/10000) (c := 314853/500000) (B := 23/20)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := step_relax hR e2 (A2 := 28249/10000) (A2' := 11929/2500) (c := 7241619/10000000) (B := 33/20)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := finish_step_sq (A2 := 11929/2500) (c := 238973427/200000000) e1 (by norm_num) (by norm_num)
  have hb2 : (29/50 : ℝ) * (3/2) = 87/100 := by norm_num
  have hb3 : (77/100 : ℝ) * (87/100) = 6699/10000 := by norm_num
  have hb4 : (47/50 : ℝ) * (6699/10000) = 314853/500000 := by norm_num
  have hb5 : (23/20 : ℝ) * (314853/500000) = 7241619/10000000 := by norm_num
  have hb6 : (33/20 : ℝ) * (7241619/10000000) = 238973427/200000000 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4; rw [hb5] at h5; rw [hb6] at h6
  linarith [show (11929/2500 : ℝ) / (4 * (238973427/200000000)) < 999/1000 by norm_num]

/-- Length 7, last three (used in `0thomas-2` predecessor bound for `h = 7`):
`t₅ + t₆ + t₇ < 138/100`. -/
theorem path7_last3 {R V₁ V₂ V₃ V₄ V₅ V₆ V₇ : E3} (hR : ‖R‖ = 1)
    (e1 : canStep R V₁) (e2 : canStep V₁ V₂) (e3 : canStep V₂ V₃)
    (e4 : canStep V₃ V₄) (e5 : canStep V₄ V₅) (e6 : canStep V₅ V₆) (e7 : canStep V₆ V₇) :
    (-inner ℝ R V₅) + (-inner ℝ R V₆) + (-inner ℝ R V₇) < 138 / 100 := by
  have h1 : -inner ℝ R V₇ ≤ Real.sqrt (1/4) * ‖V₆‖ - (1/2) * inner ℝ R V₆ := by
    have := step_last1 hR e7; norm_num at this ⊢; linarith
  have h2 := step_relax hR e6 (A2 := 1/4) (A2' := 128253/100000) (c := 3/2) (B := 29/50)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := step_relax hR e5 (A2 := 128253/100000) (A2' := 328367/100000) (c := 187/100) (B := 13/20)
    (by norm_num) (by norm_num) (by norm_num)
  have h4 := step_relax hR e4 (A2 := 328367/100000) (A2' := 445667/100000) (c := 2431/2000) (B := 17/20)
    (by norm_num) (by norm_num) (by norm_num)
  have h5 := step_relax hR e3 (A2 := 445667/100000) (A2' := 286317/50000) (c := 41327/40000) (B := 27/25)
    (by norm_num) (by norm_num) (by norm_num)
  have h6 := step_relax hR e2 (A2 := 286317/50000) (A2' := 972637/100000) (c := 1115829/1000000) (B := 79/50)
    (by norm_num) (by norm_num) (by norm_num)
  have h7 := finish_step_sq (A2 := 972637/100000) (c := 88150491/50000000) e1 (by norm_num) (by norm_num)
  have hb2 : (29/50 : ℝ) * (3/2) = 87/100 := by norm_num
  have hb3 : (13/20 : ℝ) * (187/100) = 2431/2000 := by norm_num
  have hb4 : (17/20 : ℝ) * (2431/2000) = 41327/40000 := by norm_num
  have hb5 : (27/25 : ℝ) * (41327/40000) = 1115829/1000000 := by norm_num
  have hb6 : (79/50 : ℝ) * (1115829/1000000) = 88150491/50000000 := by norm_num
  rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4; rw [hb5] at h5; rw [hb6] at h6
  linarith [show (972637/100000 : ℝ) / (4 * (88150491/50000000)) < 138/100 by norm_num]

/-! ### Any 1/2/3 Distinct Positions on a Short Arm & Two-Arm Forcing -/

/-- Any single position along a 5-step path has `tᵢ < 422/1000`. -/
theorem path5_any1 {R : E3} (hR : ‖R‖ = 1) (W : Fin 6 → E3)
    (hW0 : W 0 = R) (hstep : ∀ i : Fin 5, canStep (W i.castSucc) (W i.succ))
    (i : Fin 5) : -inner ℝ R (W i.succ) < 422 / 1000 := by
  have h1 : canStep R (W 1) := by simpa [hW0] using hstep 0
  have h2 : canStep (W 1) (W 2) := hstep 1
  have h3 : canStep (W 2) (W 3) := hstep 2
  have h4 : canStep (W 3) (W 4) := hstep 3
  have h5 : canStep (W 4) (W 5) := hstep 4
  fin_cases i
  · change -inner ℝ R (W 1) < 422 / 1000; linarith [canStep_inner_nonneg h1]
  · change -inner ℝ R (W 2) < 422 / 1000; linarith [path2_last1 hR h1 h2]
  · change -inner ℝ R (W 3) < 422 / 1000; linarith [path3_last1 hR h1 h2 h3]
  · change -inner ℝ R (W 4) < 422 / 1000; linarith [path4_last1 hR h1 h2 h3 h4]
  · change -inner ℝ R (W 5) < 422 / 1000; linarith [path5_last1 hR h1 h2 h3 h4 h5]

/-- Any two distinct positions along a 5-step path have `tᵢ + tⱼ < 747/1000`. -/
theorem path5_any2 {R : E3} (hR : ‖R‖ = 1) (W : Fin 6 → E3)
    (hW0 : W 0 = R) (hstep : ∀ i : Fin 5, canStep (W i.castSucc) (W i.succ))
    {i j : Fin 5} (hij : i < j) :
    (-inner ℝ R (W i.succ)) + (-inner ℝ R (W j.succ)) < 747 / 1000 := by
  have h1 : canStep R (W 1) := by simpa [hW0] using hstep 0
  have h2 : canStep (W 1) (W 2) := hstep 1
  have h3 : canStep (W 2) (W 3) := hstep 2
  have h4 : canStep (W 3) (W 4) := hstep 3
  have h5 : canStep (W 4) (W 5) := hstep 4
  have t1 : -inner ℝ R (W 1) ≤ 0 := neg_nonpos.mpr (canStep_inner_nonneg h1)
  have t2 : -inner ℝ R (W 2) ≤ 1 / 8 := path2_last1 hR h1 h2
  have t3 : -inner ℝ R (W 3) ≤ 1 / 4 := path3_last1 hR h1 h2 h3
  have t4 : -inner ℝ R (W 4) < 347 / 1000 := path4_last1 hR h1 h2 h3 h4
  have t5 : -inner ℝ R (W 5) ≤ 27 / 64 := path5_last1 hR h1 h2 h3 h4 h5
  have t45 : (-inner ℝ R (W 4)) + (-inner ℝ R (W 5)) < 747 / 1000 := path5_last2 hR h1 h2 h3 h4 h5
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Any three distinct positions along a 5-step path have `tᵢ + tⱼ + tₖ < 931/1000`. -/
theorem path5_any3 {R : E3} (hR : ‖R‖ = 1) (W : Fin 6 → E3)
    (hW0 : W 0 = R) (hstep : ∀ i : Fin 5, canStep (W i.castSucc) (W i.succ))
    {i j k : Fin 5} (hij : i < j) (hjk : j < k) :
    (-inner ℝ R (W i.succ)) + (-inner ℝ R (W j.succ)) + (-inner ℝ R (W k.succ)) < 931 / 1000 := by
  have h1 : canStep R (W 1) := by simpa [hW0] using hstep 0
  have h2 : canStep (W 1) (W 2) := hstep 1
  have h3 : canStep (W 2) (W 3) := hstep 2
  have h4 : canStep (W 3) (W 4) := hstep 3
  have h5 : canStep (W 4) (W 5) := hstep 4
  have t1 : -inner ℝ R (W 1) ≤ 0 := neg_nonpos.mpr (canStep_inner_nonneg h1)
  have t2 : -inner ℝ R (W 2) ≤ 1 / 8 := path2_last1 hR h1 h2
  have t3 : -inner ℝ R (W 3) ≤ 1 / 4 := path3_last1 hR h1 h2 h3
  have t4 : -inner ℝ R (W 4) < 347 / 1000 := path4_last1 hR h1 h2 h3 h4
  have t5 : -inner ℝ R (W 5) ≤ 27 / 64 := path5_last1 hR h1 h2 h3 h4 h5
  have t345 := path5_last3 hR h1 h2 h3 h4 h5
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith

/-- **Two-arm forcing `(6, 5)`** (diameter 11, central placement): if a triple of distinct
non-root vertices satisfies `t_a + t_b + t_c ≥ 1` (from coning from `R`), then at least one
vertex on the 6-step arm has `t > 253/1000`. -/
theorem twoArm_6_5_forcing {R : E3} (hR : ‖R‖ = 1)
    (W : Fin 6 → E3) (hW0 : W 0 = R) (hW : ∀ i : Fin 5, canStep (W i.castSucc) (W i.succ))
    (P : Fin 6 → E3) -- the 6 non-root vertices of the 6-arm
    (hcone : ∃ (a b c : Fin 5 ⊕ Fin 6), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (1 : ℝ) ≤ (-inner ℝ R (match a with | .inl i => W i.succ | .inr j => P j)) +
          (-inner ℝ R (match b with | .inl i => W i.succ | .inr j => P j)) +
          (-inner ℝ R (match c with | .inl i => W i.succ | .inr j => P j))) :
    ∃ j : Fin 6, 253 / 1000 < -inner ℝ R (P j) := by
  by_contra hno
  push Not at hno
  obtain ⟨a, b, c, hab, hbc, hac, hsum⟩ := hcone
  have p_le : ∀ j, -inner ℝ R (P j) ≤ 253 / 1000 := hno
  have w1 : ∀ i : Fin 5, -inner ℝ R (W i.succ) < 422 / 1000 := path5_any1 hR W hW0 hW
  have w2 : ∀ {i j : Fin 5}, i ≠ j →
      (-inner ℝ R (W i.succ)) + (-inner ℝ R (W j.succ)) < 747 / 1000 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact path5_any2 hR W hW0 hW h
    · linarith [path5_any2 hR W hW0 hW h]
  have w3 : ∀ {i j k : Fin 5}, i ≠ j → j ≠ k → i ≠ k →
      (-inner ℝ R (W i.succ)) + (-inner ℝ R (W j.succ)) + (-inner ℝ R (W k.succ)) < 931 / 1000 := by
    intro i j k hij hjk hik
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
    rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
    · linarith [path5_any3 hR W hW0 hW h1 h2]
    · exact (lt_asymm (h1.trans h2) h3).elim
    · linarith [path5_any3 hR W hW0 hW h3 h2]
    · linarith [path5_any3 hR W hW0 hW h3 h1]
    · linarith [path5_any3 hR W hW0 hW h1 h3]
    · linarith [path5_any3 hR W hW0 hW h2 h3]
    · exact (lt_asymm h3 (h2.trans h1)).elim
    · linarith [path5_any3 hR W hW0 hW h2 h1]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      cases c with
      | inl k =>
        have := w3 (fun e => hab (congrArg Sum.inl e))
          (fun e => hbc (congrArg Sum.inl e)) (fun e => hac (congrArg Sum.inl e))
        linarith
      | inr p => linarith [w2 (fun e => hab (congrArg Sum.inl e)), p_le p]
    | inr p =>
      cases c with
      | inl k => linarith [w2 (fun e => hac (congrArg Sum.inl e)), p_le p]
      | inr q => linarith [w1 i, p_le p, p_le q]
  | inr p =>
    cases b with
    | inl j =>
      cases c with
      | inl k => linarith [w2 (fun e => hbc (congrArg Sum.inl e)), p_le p]
      | inr q => linarith [w1 j, p_le p, p_le q]
    | inr q =>
      cases c with
      | inl k => linarith [w1 k, p_le p, p_le q]
      | inr r => linarith [p_le p, p_le q, p_le r]

/-- **Two-arm forcing `(7, 4)`**: if a triple of distinct non-root vertices has
`t_a + t_b + t_c ≥ 1`, then some vertex on the 7-step arm has `t > 3265/10000`. -/
theorem twoArm_7_4_forcing {R : E3} (hR : ‖R‖ = 1)
    (W : Fin 5 → E3) (hW0 : W 0 = R) (hW : ∀ i : Fin 4, canStep (W i.castSucc) (W i.succ))
    (P : Fin 7 → E3)
    (hcone : ∃ (a b c : Fin 4 ⊕ Fin 7), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (1 : ℝ) ≤ (-inner ℝ R (match a with | .inl i => W i.succ | .inr j => P j)) +
          (-inner ℝ R (match b with | .inl i => W i.succ | .inr j => P j)) +
          (-inner ℝ R (match c with | .inl i => W i.succ | .inr j => P j))) :
    ∃ j : Fin 7, 3265 / 10000 < -inner ℝ R (P j) := by
  by_contra hno
  push Not at hno
  obtain ⟨a, b, c, hab, hbc, hac, hsum⟩ := hcone
  have p_le : ∀ j, -inner ℝ R (P j) ≤ 3265 / 10000 := hno
  have e1 : canStep R (W 1) := by simpa [hW0] using hW 0
  have e2 : canStep (W 1) (W 2) := hW 1
  have e3 : canStep (W 2) (W 3) := hW 2
  have e4 : canStep (W 3) (W 4) := hW 3
  have t1 : -inner ℝ R (W 1) ≤ 0 := neg_nonpos.mpr (canStep_inner_nonneg e1)
  have t2 : -inner ℝ R (W 2) ≤ 1 / 8 := path2_last1 hR e1 e2
  have t3 : -inner ℝ R (W 3) ≤ 1 / 4 := path3_last1 hR e1 e2 e3
  have t4 : -inner ℝ R (W 4) < 347 / 1000 := path4_last1 hR e1 e2 e3 e4
  have t34 := path4_last2 hR e1 e2 e3 e4
  have t234 := path4_last3 hR e1 e2 e3 e4
  have w1 : ∀ i : Fin 4, -inner ℝ R (W i.succ) < 347 / 1000 := by
    intro i; fin_cases i
    · change -inner ℝ R (W 1) < 347 / 1000; linarith
    · change -inner ℝ R (W 2) < 347 / 1000; linarith
    · change -inner ℝ R (W 3) < 347 / 1000; linarith
    · change -inner ℝ R (W 4) < 347 / 1000; linarith
  have w2_lt : ∀ {i j : Fin 4}, i < j →
      (-inner ℝ R (W i.succ)) + (-inner ℝ R (W j.succ)) < 568 / 1000 := by
    intro i j hij
    have hv : i.val < j.val := hij
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    interval_cases iv <;> interval_cases jv <;> try omega
    · change -inner ℝ R (W 1) + -inner ℝ R (W 2) < 568 / 1000; linarith
    · change -inner ℝ R (W 1) + -inner ℝ R (W 3) < 568 / 1000; linarith
    · change -inner ℝ R (W 1) + -inner ℝ R (W 4) < 568 / 1000; linarith
    · change -inner ℝ R (W 2) + -inner ℝ R (W 3) < 568 / 1000; linarith
    · change -inner ℝ R (W 2) + -inner ℝ R (W 4) < 568 / 1000; linarith
    · change -inner ℝ R (W 3) + -inner ℝ R (W 4) < 568 / 1000; linarith
  have w2 : ∀ {i j : Fin 4}, i ≠ j →
      (-inner ℝ R (W i.succ)) + (-inner ℝ R (W j.succ)) < 568 / 1000 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact w2_lt h
    · linarith [w2_lt h]
  have w3_lt : ∀ {i j k : Fin 4}, i < j → j < k →
      (-inner ℝ R (W i.succ)) + (-inner ℝ R (W j.succ)) + (-inner ℝ R (W k.succ)) < 601 / 1000 := by
    intro i j k hij hjk
    have h1 : i.val < j.val := hij
    have h2 : j.val < k.val := hjk
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; rcases k with ⟨kv, hk⟩
    interval_cases iv <;> interval_cases jv <;> interval_cases kv <;> try omega
    · change -inner ℝ R (W 1) + -inner ℝ R (W 2) + -inner ℝ R (W 3) < 601 / 1000; linarith
    · change -inner ℝ R (W 1) + -inner ℝ R (W 2) + -inner ℝ R (W 4) < 601 / 1000; linarith
    · change -inner ℝ R (W 1) + -inner ℝ R (W 3) + -inner ℝ R (W 4) < 601 / 1000; linarith
    · change -inner ℝ R (W 2) + -inner ℝ R (W 3) + -inner ℝ R (W 4) < 601 / 1000; linarith
  have w3 : ∀ {i j k : Fin 4}, i ≠ j → j ≠ k → i ≠ k →
      (-inner ℝ R (W i.succ)) + (-inner ℝ R (W j.succ)) + (-inner ℝ R (W k.succ)) < 601 / 1000 := by
    intro i j k hij hjk hik
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
    rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
    · linarith [w3_lt h1 h2]
    · exact (lt_asymm (h1.trans h2) h3).elim
    · linarith [w3_lt h3 h2]
    · linarith [w3_lt h3 h1]
    · linarith [w3_lt h1 h3]
    · linarith [w3_lt h2 h3]
    · exact (lt_asymm h3 (h2.trans h1)).elim
    · linarith [w3_lt h2 h1]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      cases c with
      | inl k =>
        dsimp only at hsum
        linarith [w3 (fun e => hab (congrArg Sum.inl e))
          (fun e => hbc (congrArg Sum.inl e)) (fun e => hac (congrArg Sum.inl e))]
      | inr p =>
        dsimp only at hsum
        linarith [w2 (fun e => hab (congrArg Sum.inl e)), p_le p]
    | inr p =>
      cases c with
      | inl k =>
        dsimp only at hsum
        linarith [w2 (fun e => hac (congrArg Sum.inl e)), p_le p]
      | inr q =>
        dsimp only at hsum
        linarith [w1 i, p_le p, p_le q]
  | inr p =>
    cases b with
    | inl j =>
      cases c with
      | inl k =>
        dsimp only at hsum
        linarith [w2 (fun e => hbc (congrArg Sum.inl e)), p_le p]
      | inr q =>
        dsimp only at hsum
        linarith [w1 j, p_le p, p_le q]
    | inr q =>
      cases c with
      | inl k =>
        dsimp only at hsum
        linarith [w1 k, p_le p, p_le q]
      | inr r =>
        dsimp only at hsum
        linarith [p_le p, p_le q, p_le r]

/-! ### Chebyshev Containing Balls (Equations (3)–(4)) -/

/-- Shifted Chebyshev polynomial of the second kind: `chebU u (j + 1) = U_j(u)`. -/
def chebU (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * u * chebU u (n + 1) - chebU u n

/-- Cassini identity: `U_k(u)² - U_{k-1}(u) U_{k+1}(u) = 1`. -/
theorem chebU_cassini (u : ℝ) (k : ℕ) :
    chebU u (k + 1) ^ 2 - chebU u k * chebU u (k + 2) = 1 := by
  induction k with
  | zero => simp [chebU]
  | succ m ih =>
    have h1 : chebU u (m + 3) = 2 * u * chebU u (m + 2) - chebU u (m + 1) := rfl
    have h2 : chebU u (m + 2) = 2 * u * chebU u (m + 1) - chebU u m := rfl
    change chebU u (m + 2) ^ 2 - chebU u (m + 1) * chebU u (m + 3) = 1
    rw [h1]
    linear_combination ih + chebU u (m + 2) * h2

/-- **Completed-Square Elimination (Equation (4) of `0thomas-2`)**:
for any `k`-step walk `V → Z` (`k ≥ 1`) and `u > 0` with `U_1(u), ..., U_k(u) > 0`,
`U_k(u) ‖Z‖² - 2 u^k ⟨Z, V⟩ - u^{2k} U_{k-2}(u) ‖V‖² ≤ 0`. -/
theorem cheb_quad_form {k : ℕ} {V Z : E3} {u : ℝ} (hk : 1 ≤ k) (hu : 0 < u)
    (hpos : ∀ j, 1 ≤ j → j ≤ k → 0 < chebU u (j + 1)) (w : Walk k V Z) :
    chebU u (k + 1) * ‖Z‖ ^ 2 - 2 * u ^ k * inner ℝ Z V -
      u ^ (2 * k) * chebU u (k - 1) * ‖V‖ ^ 2 ≤ 0 := by
  have split_last : ∀ {n : ℕ} {A B : E3}, Walk (n + 1) A B →
      ∃ C, Walk n A C ∧ canStep C B := by
    intro n A B wn
    induction n generalizing A with
    | zero =>
      cases wn with
      | cons e t => cases t; exact ⟨A, .nil, e⟩
    | succ s ih =>
      cases wn with
      | cons e t =>
        obtain ⟨C, wAC, eCB⟩ := ih t
        exact ⟨C, .cons e wAC, eCB⟩
  have snoc_step : ∀ {r : ℕ} {X Y W : E3}, 1 ≤ r →
      (∀ j, 1 ≤ j → j ≤ r + 1 → 0 < chebU u (j + 1)) →
      chebU u (r + 1) * ‖Y‖ ^ 2 - 2 * u ^ r * inner ℝ Y X -
        u ^ (2 * r) * chebU u (r - 1) * ‖X‖ ^ 2 ≤ 0 →
      canStep Y W →
      chebU u (r + 2) * ‖W‖ ^ 2 - 2 * u ^ (r + 1) * inner ℝ W X -
        u ^ (2 * (r + 1)) * chebU u r * ‖X‖ ^ 2 ≤ 0 := by
    intro r X Y W hr hp hprev hstep
    have hUr : 0 < chebU u (r + 1) := hp r hr (Nat.le_succ r)
    have hUrm1 : 0 < chebU u r := by
      cases r with
      | zero => omega
      | succ s =>
        cases s with
        | zero => simp [chebU]
        | succ t => exact hp (t + 1) (by omega) (by omega)
    have hrec : chebU u (r + 2) = 2 * u * chebU u (r + 1) - chebU u r := rfl
    have hcass : chebU u r ^ 2 - chebU u (r - 1) * chebU u (r + 1) = 1 := by
      cases r with
      | zero => omega
      | succ s => simpa using chebU_cassini u s
    let c := chebU u r
    let d := chebU u (r + 1)
    let e := chebU u (r - 1)
    have hexp : ‖d • Y - (c • W + u ^ r • X)‖ ^ 2 =
        d ^ 2 * ‖Y‖ ^ 2 - 2 * d * c * inner ℝ W Y - 2 * d * u ^ r * inner ℝ Y X +
        c ^ 2 * ‖W‖ ^ 2 + 2 * c * u ^ r * inner ℝ W X + u ^ (2 * r) * ‖X‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real,
        norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hUr, abs_of_pos hUrm1, abs_of_pos (pow_pos hu r),
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_comm Y W]
      ring
    -- Check exact identity in `W, Y, X` (without extra `u^2` factor!):
    -- d * (U_{r+1}|W|² - 2 u^{r+1} ⟨W,X⟩ - u^{2r+2} c |X|²)
    --   = u² ( d*(d|Y|² - 2 u^r ⟨Y,X⟩ - u^{2r} e |X|²) )  <-- NO! Check coeff of ⟨W,X⟩:
    --   RHS has +2 c u^r ⟨W,X⟩ (with -‖...‖² gives -2 c u^r ⟨W,X⟩), multiply by u: gives -2 u^{r+1} c ⟨W,X⟩!
    --   Wait: replace `c • W` by `(c / u) • W` — i.e., multiply by `u`!
    --   ‖d • Y - (c • (W / u) + u^r • X)‖²  => multiply by `u²`:
    --   ‖(u * d) • Y - (c • W + u^{r+1} • X)‖²!
    have hexp2 : ‖(u * d) • Y - (c • W + u ^ (r + 1) • X)‖ ^ 2 =
        u ^ 2 * d ^ 2 * ‖Y‖ ^ 2 - 2 * u * d * c * inner ℝ W Y - 2 * u ^ (r + 2) * d * inner ℝ Y X +
        c ^ 2 * ‖W‖ ^ 2 + 2 * c * u ^ (r + 1) * inner ℝ W X + u ^ (2 * (r + 1)) * ‖X‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real,
        norm_smul, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos hu hUr), abs_of_pos hUrm1, abs_of_pos (pow_pos hu (r + 1)),
        inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_comm Y W]
      ring
    have hcomb : c * (chebU u (r + 2) * ‖W‖ ^ 2 - 2 * u ^ (r + 1) * inner ℝ W X -
        u ^ (2 * (r + 1)) * c * ‖X‖ ^ 2) =
        u ^ 2 * d * (d * ‖Y‖ ^ 2 - 2 * u ^ r * inner ℝ Y X - u ^ (2 * r) * e * ‖X‖ ^ 2) +
        2 * u * d * c * (‖W‖ ^ 2 - inner ℝ W Y) -
        ‖(u * d) • Y - (c • W + u ^ (r + 1) • X)‖ ^ 2 := by
      rw [hexp2, hrec]
      have hu1 : u ^ (r + 2) = u ^ 2 * u ^ r := by ring
      have hu2 : u ^ (2 * (r + 1)) = u ^ 2 * u ^ (2 * r) := by ring
      rw [hu1, hu2]
      change c * ((2 * u * d - c) * ‖W‖ ^ 2 - 2 * u ^ (r + 1) * inner ℝ W X -
          u ^ 2 * u ^ (2 * r) * c * ‖X‖ ^ 2) = _
      linear_combination -(u ^ 2 * u ^ (2 * r) * ‖X‖ ^ 2) * hcass
    have h1 : ‖W‖ ^ 2 - inner ℝ W Y ≤ 0 := by
      rw [real_inner_comm]; unfold canStep at hstep; linarith
    have h2 : u ^ 2 * d * (d * ‖Y‖ ^ 2 - 2 * u ^ r * inner ℝ Y X - u ^ (2 * r) * e * ‖X‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hprev
    have h3 : 2 * u * d * c * (‖W‖ ^ 2 - inner ℝ W Y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    have h4 : 0 ≤ ‖(u * d) • Y - (c • W + u ^ (r + 1) • X)‖ ^ 2 := sq_nonneg _
    have hlhs : c * (chebU u (r + 2) * ‖W‖ ^ 2 - 2 * u ^ (r + 1) * inner ℝ W X -
        u ^ (2 * (r + 1)) * c * ‖X‖ ^ 2) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hlhs hUrm1
  induction k generalizing Z with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      cases w with
      | cons e t =>
        cases t
        have hU2 : chebU u 2 = 2 * u := by simp [chebU]
        have hU0 : chebU u 0 = 0 := rfl
        rw [show (0 : ℕ) + 1 = 1 by rfl, hU2, show (1 : ℕ) - 1 = 0 by rfl, hU0,
          pow_one, mul_zero, zero_mul, sub_zero]
        unfold canStep at e
        rw [real_inner_comm]
        nlinarith [hu]
    | succ s =>
      obtain ⟨C, wVC, eCZ⟩ := split_last w
      have hprev := ih (by omega) (fun j hj1 hj2 => hpos j hj1 (hj2.trans (Nat.le_succ _))) wVC
      exact snoc_step (by omega) hpos hprev eCZ

/-- **Chebyshev Containing Ball (Equation (3) of `0thomas-2`)**:
for any `k`-step walk `V → Z` (`k ≥ 1`), `u > 0`, and `U_1(u), ..., U_k(u) > 0`,
`‖Z - β • V‖ ≤ γ ‖V‖` where `β = u^k / U_k(u)` and `γ = β * U_{k-1}(u)`. -/
theorem cheb_ball {k : ℕ} {V Z : E3} {u : ℝ} (hk : 1 ≤ k) (hu : 0 < u)
    (hpos : ∀ j, 1 ≤ j → j ≤ k → 0 < chebU u (j + 1)) (w : Walk k V Z) :
    let β := u ^ k / chebU u (k + 1)
    let γ := β * chebU u k
    ‖Z - β • V‖ ≤ γ * ‖V‖ := by
  intro β γ
  have hUk : 0 < chebU u (k + 1) := hpos k hk le_rfl
  have hUkm1 : 0 < chebU u k := by
    cases k with
    | zero => omega
    | succ s =>
      cases s with
      | zero => simp [chebU]
      | succ t => exact hpos (t + 1) (by omega) (by omega)
  have hq := cheb_quad_form hk hu hpos w
  have hcass : chebU u k ^ 2 - chebU u (k - 1) * chebU u (k + 1) = 1 := by
    cases k with
    | zero => omega
    | succ s => simpa using chebU_cassini u s
  have hsq : ‖Z - β • V‖ ^ 2 ≤ (γ * ‖V‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (pow_pos hu k) hUk),
      real_inner_smul_right, mul_pow]
    have hmul : chebU u (k + 1) ^ 2 * (‖Z‖ ^ 2 - 2 * β * inner ℝ Z V + β ^ 2 * ‖V‖ ^ 2 -
        γ ^ 2 * ‖V‖ ^ 2) =
        chebU u (k + 1) * (chebU u (k + 1) * ‖Z‖ ^ 2 - 2 * u ^ k * inner ℝ Z V -
        u ^ (2 * k) * chebU u (k - 1) * ‖V‖ ^ 2) := by
      dsimp [β, γ]
      field_simp [hUk.ne']
      rw [show u ^ (2 * k) = (u ^ k) ^ 2 by ring]
      linear_combination -((u ^ k) ^ 2 * ‖V‖ ^ 2) * hcass
    have hrhs : chebU u (k + 1) * (chebU u (k + 1) * ‖Z‖ ^ 2 - 2 * u ^ k * inner ℝ Z V -
        u ^ (2 * k) * chebU u (k - 1) * ‖V‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hUk.le hq
    have hpos2 : 0 < chebU u (k + 1) ^ 2 := sq_pos_of_pos hUk
    nlinarith
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (div_nonneg (pow_pos hu k).le hUk.le) hUkm1.le) (norm_nonneg V))

/-- Support bound corollary of `cheb_ball`:
`⟨N, Z⟩ ≤ β ⟨N, V⟩ + γ ‖N‖ ‖V‖`. -/
theorem cheb_support {k : ℕ} {V Z N : E3} {u : ℝ} (hk : 1 ≤ k) (hu : 0 < u)
    (hpos : ∀ j, 1 ≤ j → j ≤ k → 0 < chebU u (j + 1)) (w : Walk k V Z) :
    let β := u ^ k / chebU u (k + 1)
    let γ := β * chebU u k
    inner ℝ N Z ≤ β * inner ℝ N V + γ * ‖N‖ * ‖V‖ := by
  intro β γ
  have hb := cheb_ball hk hu hpos w
  have hsplit : inner ℝ N Z = β * inner ℝ N V + inner ℝ N (Z - β • V) := by
    rw [inner_sub_right, real_inner_smul_right]; ring
  have hcs : inner ℝ N (Z - β • V) ≤ ‖N‖ * (γ * ‖V‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg N))
  linarith

/-! ### Universal Trigonometric Arc Inequality (Equation (7)) -/

/-- For all `b : ℕ` and `u ≥ 0` with `b * u ≤ π / 2`:
`cos (b * u) ≤ cos^b u` and `sin (b * u) ≤ b * cos^{b-1} u * sin u`. -/
theorem cos_sin_mul_bounds (b : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hbu : (b : ℝ) * u ≤ π / 2) :
    Real.cos ((b : ℝ) * u) ≤ Real.cos u ^ b ∧
    (1 ≤ b → Real.sin ((b : ℝ) * u) ≤ (b : ℝ) * Real.cos u ^ (b - 1) * Real.sin u) := by
  induction b with
  | zero => simp
  | succ m ih =>
    have hmu : (m : ℝ) * u ≤ π / 2 := by
      have hm1 : (m : ℝ) ≤ (m + 1 : ℝ) := by linarith
      push_cast at hbu
      nlinarith
    have ⟨ihc, ihs⟩ := ih hmu
    have hu_le : u ≤ π / 2 := by
      have h1m : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith
      push_cast at hbu
      nlinarith
    have hcos_u : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu_le⟩
    have hsin_u : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
    have hsin_m : 0 ≤ Real.sin ((m : ℝ) * u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hadd_c : Real.cos ((m + 1 : ℝ) * u) =
        Real.cos ((m : ℝ) * u) * Real.cos u - Real.sin ((m : ℝ) * u) * Real.sin u := by
      rw [show (m + 1 : ℝ) * u = (m : ℝ) * u + u by ring, Real.cos_add]
    have hadd_s : Real.sin ((m + 1 : ℝ) * u) =
        Real.sin ((m : ℝ) * u) * Real.cos u + Real.cos ((m : ℝ) * u) * Real.sin u := by
      rw [show (m + 1 : ℝ) * u = (m : ℝ) * u + u by ring, Real.sin_add]
    constructor
    · push_cast
      rw [hadd_c, pow_succ]
      have h1 : Real.cos ((m : ℝ) * u) * Real.cos u ≤ Real.cos u ^ m * Real.cos u :=
        mul_le_mul_of_nonneg_right ihc hcos_u
      have h2 : 0 ≤ Real.sin ((m : ℝ) * u) * Real.sin u := mul_nonneg hsin_m hsin_u
      linarith
    · intro _
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [hadd_s]
      cases m with
      | zero => simp
      | succ k =>
        have ihs' := ihs (Nat.succ_pos k)
        have h1 : Real.sin ((k + 1 : ℕ) * u) * Real.cos u ≤
            ((k + 1 : ℕ) : ℝ) * Real.cos u ^ k * Real.sin u * Real.cos u :=
          mul_le_mul_of_nonneg_right ihs' hcos_u
        have h2 : Real.cos ((k + 1 : ℕ) * u) * Real.sin u ≤ Real.cos u ^ (k + 1) * Real.sin u :=
          mul_le_mul_of_nonneg_right ihc hsin_u
        push_cast at h1 h2 ⊢
        rw [show Real.cos u ^ (k + 1) = Real.cos u ^ k * Real.cos u by rw [pow_succ]] at h2 ⊢
        linarith

/-- **Universal Trigonometric Arc Inequality (Equation (7) of `0thomas-2`)**:
for ALL `b : ℕ` (`1 ≤ b`) and `γ ∈ [0, π / 2]`,
`cos γ ≥ b * cos^b (γ / b) - (b - 1)`. -/
theorem cos_ge_lin_cos_pow {b : ℕ} (hb : 1 ≤ b) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγpi : γ ≤ π / 2) :
    (b : ℝ) * Real.cos (γ / b) ^ b - ((b : ℝ) - 1) ≤ Real.cos γ := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let f : ℝ → ℝ := fun u => Real.cos ((b : ℝ) * u) - (b : ℝ) * Real.cos u ^ b + ((b : ℝ) - 1)
  have hderiv : ∀ u : ℝ, HasDerivAt f
      ((b : ℝ) * ((b : ℝ) * Real.cos u ^ (b - 1) * Real.sin u - Real.sin ((b : ℝ) * u))) u := by
    intro u
    have h1 : HasDerivAt (fun x => Real.cos ((b : ℝ) * x)) (-Real.sin ((b : ℝ) * u) * b) u :=
      ((Real.hasDerivAt_cos ((b : ℝ) * u)).comp u ((hasDerivAt_id u).const_mul (b : ℝ))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => (b : ℝ) * Real.cos x ^ b)
        ((b : ℝ) * ((b : ℝ) * Real.cos u ^ (b - 1) * (-Real.sin u))) u :=
      (((Real.hasDerivAt_cos u).pow b).const_mul (b : ℝ))
    exact ((h1.sub h2).add_const ((b : ℝ) - 1)).congr_deriv (by ring)
  have hmono : MonotoneOn f (Icc 0 (π / (2 * b))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (by dsimp [f]; fun_prop : Continuous f).continuousOn
    · intro u _; exact (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u).deriv]
      have hbu : (b : ℝ) * u ≤ π / 2 := by
        have := hu.2.le; rw [le_div_iff₀ (by positivity)] at this; linarith
      have hsin := (cos_sin_mul_bounds b hu.1.le hbu).2 hb
      exact mul_nonneg hb_pos.le (sub_nonneg.mpr hsin)
  have hmem : γ / b ∈ Icc 0 (π / (2 * b)) := by
    refine ⟨div_nonneg hγ0 hb_pos.le, ?_⟩
    rw [div_le_div_iff₀ hb_pos (by positivity)]; nlinarith
  have h0_mem : (0 : ℝ) ∈ Icc 0 (π / (2 * b)) := ⟨le_rfl, by positivity⟩
  have hf_ge := hmono h0_mem hmem hmem.1
  simp only [f, mul_zero, Real.cos_zero, one_pow, mul_one] at hf_ge
  rw [mul_div_cancel₀ γ hb_pos.ne'] at hf_ge
  linarith

/-- **Geometric Arc Lower Bound (Equation (7) of `0thomas-2`)**:
for any `b`-step walk `P → Q` (`b ≥ 1`, `Q ≠ 0`, `∠ (Q, P) ≤ π / 2`) with `‖P‖ ≤ M`,
letting `e = ‖Q‖⁻¹ • Q`:
`⟨e, P⟩ ≥ b * ‖Q‖ - (b - 1) * M`. -/
theorem walk_arc_lower {b : ℕ} (hb : 1 ≤ b) {P Q : E3} {M : ℝ}
    (w : Walk b P Q) (hQ : Q ≠ 0) (hPM : ‖P‖ ≤ M) (hang : angle Q P ≤ π / 2) :
    (b : ℝ) * ‖Q‖ - ((b : ℝ) - 1) * M ≤ inner ℝ (‖Q‖⁻¹ • Q) P := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hP : P ≠ 0 := by
    intro hp; subst hp
    exact hQ (norm_eq_zero.mp (le_antisymm (by simpa using w.norm_le) (norm_nonneg Q)))
  have hM_nn : 0 ≤ M := (norm_nonneg P).trans hPM
  -- Apply `walk_cos_bound` with N = Q (gives `‖Q‖² ≤ ‖Q‖ ‖P‖ cos^{b+1}(γ/(b+1))`) — even better,
  -- directly get `‖Q‖ ≤ ‖P‖ cos^b(γ / b)` from the walk!
  have hrad : ‖Q‖ ≤ ‖P‖ * Real.cos (angle Q P / b) ^ b := by
    have hstep_cos : ∀ {k : ℕ} {A B : E3}, Walk k A B → A ≠ 0 → B ≠ 0 →
        ∃ (α : Fin k → ℝ), (∀ i, 0 ≤ α i ∧ α i ≤ π / 2) ∧
          angle A B ≤ ∑ i, α i ∧ ‖B‖ ≤ ‖A‖ * ∏ i, Real.cos (α i) := by
      intro k A B wk
      induction wk with
      | nil => intro hA _; exact ⟨Fin.elim0, fun i => i.elim0, by simp [angle_self hA], by simp⟩
      | @cons r X Y Z edge tail ih =>
        intro hX hZ
        have hY : Y ≠ 0 := by
          intro hy; subst hy
          exact hZ (norm_eq_zero.mp (le_antisymm (by simpa using tail.norm_le) (norm_nonneg Z)))
        obtain ⟨β, hβ, hβang, hβnorm⟩ := ih hY hZ
        refine ⟨Fin.cons (angle X Y) β,
          fun i => Fin.cases ⟨angle_nonneg X Y, canStep_angle_le_pi_div_two edge hX hY⟩ hβ i,
          by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; linarith [angle_triangle_e3 X Y Z, hβang],
          by
            rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
            have h2 : 0 ≤ ∏ i, Real.cos (β i) := Finset.prod_nonneg fun i _ =>
              Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hβ i).1, Real.pi_pos], (hβ i).2⟩
            exact hβnorm.trans (by
              have := mul_le_mul_of_nonneg_right (canStep_norm_le_mul_cos edge) h2; linarith)⟩
    obtain ⟨α, hα, hαang, hαnorm⟩ := hstep_cos w hP hQ
    by_cases hall : ∀ i, α i < π / 2
    · have havg_lt : (∑ i, α i) / b < π / 2 := by
        rw [div_lt_iff₀ hb_pos]
        have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hb⟩⟩)
          fun i _ => hall i
        simpa [mul_comm] using this
      have havg_nn : 0 ≤ (∑ i, α i) / b :=
        div_nonneg (Finset.sum_nonneg fun i _ => (hα i).1) hb_pos.le
      have hang_div : angle Q P / b ≤ (∑ i, α i) / b :=
        div_le_div_of_nonneg_right (by rwa [angle_comm]) hb_pos.le
      have hpi2 : π / 2 ≤ π := by linarith [Real.pi_pos]
      have hprod : ∏ i, Real.cos (α i) ≤ Real.cos (angle Q P / b) ^ b :=
        (prod_cos_le_cos_avg hb α (fun i => ⟨(hα i).1, hall i⟩)).trans
          (pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], havg_lt.le⟩)
            (Real.strictAntiOn_cos.antitoneOn
              ⟨div_nonneg (angle_nonneg Q P) hb_pos.le,
                (div_le_self (angle_nonneg Q P) (by exact_mod_cast hb)).trans (hang.trans hpi2)⟩
              ⟨havg_nn, havg_lt.le.trans hpi2⟩ hang_div) b)
      exact hαnorm.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg P))
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have heq : α i₀ = π / 2 := le_antisymm (hα i₀).2 hi₀
      have hp0 : ∏ i, Real.cos (α i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [heq, Real.cos_pi_div_two])
      rw [hp0, mul_zero] at hαnorm
      exact (hQ (norm_eq_zero.mp (le_antisymm hαnorm (norm_nonneg Q)))).elim
  have hcos_ineq := cos_ge_lin_cos_pow hb (angle_nonneg Q P) hang
  have he_eq : inner ℝ (‖Q‖⁻¹ • Q) P = ‖P‖ * Real.cos (angle Q P) := by
    rw [real_inner_smul_left, cos_angle]
    field_simp [norm_ne_zero_iff.mpr hQ, norm_ne_zero_iff.mpr hP]
  have h1 : (b : ℝ) * ‖Q‖ ≤ (b : ℝ) * ‖P‖ * Real.cos (angle Q P / b) ^ b := by
    have := mul_le_mul_of_nonneg_left hrad hb_pos.le; linarith
  have h2 : (b : ℝ) * ‖P‖ * Real.cos (angle Q P / b) ^ b - ((b : ℝ) - 1) * ‖P‖ ≤
      ‖P‖ * Real.cos (angle Q P) := by
    have := mul_le_mul_of_nonneg_left hcos_ineq (norm_nonneg P); linarith
  have h3 : ((b : ℝ) - 1) * ‖P‖ ≤ ((b : ℝ) - 1) * M := by
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_left hPM (sub_nonneg.mpr hb1)
  linarith

end Lean13.Support

#print axioms Lean13.Support.canStep_iff_ball
#print axioms Lean13.Support.backward_transfer
#print axioms Lean13.Support.first_step_cap
#print axioms Lean13.Support.walk_cos_bound
#print axioms Lean13.Support.path4_last1
#print axioms Lean13.Support.path4_last2
#print axioms Lean13.Support.path4_last3
#print axioms Lean13.Support.path5_last1
#print axioms Lean13.Support.path5_last2
#print axioms Lean13.Support.path5_last3
#print axioms Lean13.Support.path6_last1
#print axioms Lean13.Support.path6_last2
#print axioms Lean13.Support.path7_last1
#print axioms Lean13.Support.path7_last2
#print axioms Lean13.Support.path7_last3
#print axioms Lean13.Support.twoArm_6_5_forcing
#print axioms Lean13.Support.twoArm_7_4_forcing
#print axioms Lean13.Support.chebU_cassini
#print axioms Lean13.Support.cheb_quad_form
#print axioms Lean13.Support.cheb_ball
#print axioms Lean13.Support.cheb_support
#print axioms Lean13.Support.cos_ge_lin_cos_pow
#print axioms Lean13.Support.walk_arc_lower
