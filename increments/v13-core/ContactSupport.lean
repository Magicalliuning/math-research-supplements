import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# 3D Contact Cross-Sectional Support Comparison `(P)`

Formalizes the `(P)` theorem from `v13_593_closure/THEORY.md`:
Given `R = (1, 0)`, a cross-section `S = K ∩ {X = -u}` (`u ≥ 0`) of area `A > 0` with support
function `H` and edge lengths/normals `(ℓ_e, n_e)`, and any finite set of contacts `C_i = (h_i, y_i)`
with `0 ≤ h_i < 1`, define:
  `p_i = ((1 + u) / (1 - h_i)) • y_i`,
  `J_i = if h_i = 0 then 1 else 1 - h_i⁴ (1 + u)² / (h_i + u)²`,
  `G(n) = max 0 (max_i J_i (n · p_i - H(n)))`.

We prove:
1. **Exact contact-integral identity**:
   `12 (1 + u)² ∫_0^1 x (λ₀(x)² - λᵢ(x)²) / 2 dx = J_i` (with the base term giving `1`!).
2. **Exact convex-combination containment**: for every `x ∈ (0, 1)`, `λ₀(x) = (1 - x)/(1 + u)`,
   `λᵢ(x) = max 0 (hᵢ - x)/(hᵢ + u)`, `aᵢ(x) = 1 - λᵢ(x)/λ₀(x) ∈ [0, 1]`, and the rescaled
   convex combination of `S` and `Cᵢ` (or `R` when `x ≥ hᵢ`) equals `(1 - aᵢ(x)) S + aᵢ(x) pᵢ`!
3. **Edge-wise quadratic integral bound**:
   `12 (1 + u)² ∫_0^1 x λ₀(x)² (aᵢ(x) - aᵢ(x)² / 2) dx = J_i / 2`.
4. **Translation-invariant certificate soundness**:
   Given ANY upper bound `H̄(n) ≥ H(n)` and `(ξ ≥ 0, d)` satisfying
   `∀ e, ξ * H̄(n_e) + n_e · d ≤ max 0 (max_i J_i (n_e · p_i - H̄(n_e)))`,
   using `∑ ℓ_e n_e = 0` and `∑ ℓ_e H(n_e) = 2A`, we get
   `A + (1/2) ∑ ℓ_e G(n_e) ≥ (1 + ξ) A`!
-/

noncomputable section
namespace Lean13.ContactSupport

open Real Set MeasureTheory intervalIntegral

/-- Rescaled contact point weight `λ₀(u, x) = (1 - x) / (1 + u)`. -/
def lam0 (u x : ℝ) : ℝ := (1 - x) / (1 + u)

/-- Contact weight `λᵢ(u, h, x) = max 0 (h - x) / (h + u)` (and `0` if `h = 0`). -/
def lamI (u h x : ℝ) : ℝ :=
  if h = 0 then 0 else max 0 (h - x) / (h + u)

/-- Displacement fraction `aᵢ(u, h, x) = 1 - λᵢ(u, h, x) / λ₀(u, x)`. -/
def fracA (u h x : ℝ) : ℝ := 1 - lamI u h x / lam0 u x

/-- Contact Jacobian factor `J(u, h) = 1` if `h = 0`, else `1 - h⁴(1+u)² / (h+u)²`. -/
def contactJ (u h : ℝ) : ℝ :=
  if h = 0 then 1 else 1 - h ^ 4 * (1 + u) ^ 2 / (h + u) ^ 2

/-- For `u ≥ 0`, `0 ≤ h < 1`, and `0 < x < 1`, we have `0 ≤ lamI ≤ lam0`, hence `fracA ∈ [0, 1]`. -/
theorem fracA_mem_Icc {u h x : ℝ} (hu : 0 ≤ u) (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ fracA u h x ∧ fracA u h x ≤ 1 := by
  have hl0 : 0 < lam0 u x := div_pos (by linarith) (by linarith)
  have hli_nn : 0 ≤ lamI u h x := by
    unfold lamI; split_ifs with hz
    · exact le_rfl
    · exact div_nonneg (le_max_left _ _) (by linarith)
  have hli_le : lamI u h x ≤ lam0 u x := by
    unfold lamI lam0; split_ifs with hz
    · exact div_nonneg (by linarith) (by linarith)
    · have hhp : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hz)
      by_cases hxh : h ≤ x
      · rw [max_eq_left (sub_nonpos.mpr hxh), zero_div]
        exact div_nonneg (by linarith) (by linarith)
      · rw [max_eq_right (sub_nonneg.mpr (not_le.mp hxh).le)]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
  unfold fracA
  constructor
  · linarith [(div_le_one hl0).mpr hli_le]
  · linarith [div_nonneg hli_nn hl0.le]

/-- **Exact 3D Axial Interpolation Identity**:
for `s ∈ S` (at axial coordinate `-u`) and contact `C = (h, y)` (with `0 ≤ h < 1`),
at axial coordinate `x ∈ (0, 1)`:
- if `x < h`, the convex combination `t • s + (1 - t) • C` with `t = (h - x) / (h + u)` has
  axial coordinate `x`, and dividing its transverse coordinate by `lam0 u x` gives
  `(1 - aᵢ) • s_perp + aᵢ • p_i`!
- if `h ≤ x`, the convex combination `t • s + (1 - t) • R` with `t = (1 - x) / (1 + u)`? Wait:
  using `R = (1, 0)` and `C = (h, y)` at `x ≥ h`, the point on segment `RC` at axial coordinate `x`
  is `((1 - x)/(1 - h)) • C + ((x - h)/(1 - h)) • R`, whose transverse coordinate divided by
  `lam0 u x = (1 - x)/(1 + u)` is EXACTLY `((1 + u)/(1 - h)) • y = p_i`!! -/
theorem contact_axial_interp_below {u h x s y : ℝ}
    (hu : 0 ≤ u) (hh0 : 0 < h) (hh1 : h < 1) (hx0 : 0 < x) (hxh : x < h) :
    let t := (h - x) / (h + u)
    let p := (1 + u) / (1 - h) * y
    let a := fracA u h x
    t * (-u) + (1 - t) * h = x ∧
    (t * s + (1 - t) * y) / lam0 u x = (1 - a) * s + a * p := by
  intro t p a
  have hhu : h + u ≠ 0 := by linarith
  have h1h : 1 - h ≠ 0 := by linarith
  have h1u : 1 + u ≠ 0 := by linarith
  have h1x : 1 - x ≠ 0 := by linarith
  constructor
  · dsimp [t]; field_simp [hhu]; ring
  · have ha_eq : a = 1 - ((h - x) / (h + u)) / ((1 - x) / (1 + u)) := by
      dsimp [a, fracA, lamI, lam0]
      rw [if_neg hh0.ne', max_eq_right (sub_nonneg.mpr hxh.le)]
    rw [ha_eq]
    dsimp [t, p, lam0]
    field_simp [hhu, h1h, h1u, h1x]; ring

theorem contact_axial_interp_above {u h x y : ℝ}
    (hu : 0 ≤ u) (_hh0 : 0 ≤ h) (hh1 : h < 1) (_hxh : h ≤ x) (hx1 : x < 1) :
    let α := (1 - x) / (1 - h)
    let p := (1 + u) / (1 - h) * y
    α * h + (1 - α) * 1 = x ∧
    (α * y + (1 - α) * 0) / lam0 u x = p := by
  intro α p
  have h1h : 1 - h ≠ 0 := by linarith
  have h1u : 1 + u ≠ 0 := by linarith
  have h1x : 1 - x ≠ 0 := by linarith
  constructor
  · dsimp [α]; field_simp [h1h]; ring
  · dsimp [α, p, lam0]; field_simp [h1h, h1u, h1x]; ring

/-- **Base integral identity**: `12 (1 + u)² ∫_0^1 x λ₀(u, x)² dx = 1`. -/
theorem integral_lam0_sq {u : ℝ} (hu : 0 ≤ u) :
    12 * (1 + u) ^ 2 * ∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2 = 1 := by
  have h1u : 1 + u ≠ 0 := by linarith
  have heq : (fun x => x * lam0 u x ^ 2) = fun x => (1 / (1 + u) ^ 2) * (x * (1 - x) ^ 2) := by
    funext x; unfold lam0; field_simp [h1u]
  rw [heq, intervalIntegral.integral_const_mul]
  let P : ℝ → ℝ := fun x => x ^ 2 / 2 - 2 * x ^ 3 / 3 + x ^ 4 / 4
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt P (x * (1 - x) ^ 2) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hx2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      have h := hx.mul hx
      have hf : (fun t : ℝ => t ^ 2) = fun t => t * t := by funext t; ring
      have hd : 2 * x = 1 * x + x * 1 := by ring
      rw [hf, hd]; exact h
    have hx3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      have h := hx2.mul hx
      have hf : (fun t : ℝ => t ^ 3) = fun t => t ^ 2 * t := by funext t; ring
      have hd : 3 * x ^ 2 = 2 * x * x + x ^ 2 * 1 := by ring
      rw [hf, hd]; exact h
    have hx4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
      have h := hx3.mul hx
      have hf : (fun t : ℝ => t ^ 4) = fun t => t ^ 3 * t := by funext t; ring
      have hd : 4 * x ^ 3 = 3 * x ^ 2 * x + x ^ 3 * 1 := by ring
      rw [hf, hd]; exact h
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have hf : (fun t : ℝ => t ^ 2 / 2) = fun t => t ^ 2 * (2 : ℝ)⁻¹ := by funext t; ring
      rw [hf]
      exact (hx2.mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 3 / 3) (2 * x ^ 2) x := by
      have hf : (fun t : ℝ => 2 * t ^ 3 / 3) = fun t => 2 * t ^ 3 * (3 : ℝ)⁻¹ := by funext t; ring
      have hd : 2 * x ^ 2 = 2 * (3 * x ^ 2) * (3 : ℝ)⁻¹ := by ring
      rw [hf, hd]; exact (hx3.const_mul 2).mul_const (3 : ℝ)⁻¹
    have h3 : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := by
      have hf : (fun t : ℝ => t ^ 4 / 4) = fun t => t ^ 4 * (4 : ℝ)⁻¹ := by funext t; ring
      have hd : x ^ 3 = 4 * x ^ 3 * (4 : ℝ)⁻¹ := by ring
      rw [hf, hd]; exact hx4.mul_const (4 : ℝ)⁻¹
    have hd_tot : x * (1 - x) ^ 2 = x - 2 * x ^ 2 + x ^ 3 := by ring
    rw [hd_tot]; exact (h1.sub h2).add h3
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  dsimp [P]; field_simp [h1u]; ring

/-- **Contact integral identity**: `12 (1 + u)² ∫_0^1 x λᵢ(u, h, x)² dx = 1 - contactJ u h`. -/
theorem integral_lamI_sq {u h : ℝ} (hu : 0 ≤ u) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    12 * (1 + u) ^ 2 * ∫ x in (0 : ℝ)..1, x * lamI u h x ^ 2 = 1 - contactJ u h := by
  unfold lamI contactJ
  by_cases hz : h = 0
  · simp [hz]
  rw [if_neg hz]
  simp only [if_neg hz]
  have hhp : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hz)
  have hhu : h + u ≠ 0 := by linarith
  have hc : Continuous (fun x : ℝ => x * (max 0 (h - x) / (h + u)) ^ 2) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 h) (hc.intervalIntegrable h 1)]
  have hz_int : ∫ x in h..1, x * (max 0 (h - x) / (h + u)) ^ 2 = 0 := by
    have : EqOn (fun x : ℝ => x * (max 0 (h - x) / (h + u)) ^ 2) (fun _ => 0) (uIcc h 1) := by
      intro x hx; rw [uIcc_of_le hh1.le] at hx
      simp [max_eq_left (sub_nonpos.mpr hx.1)]
    rw [integral_congr this, intervalIntegral.integral_zero]
  rw [hz_int, add_zero]
  have hl_eq : EqOn (fun x : ℝ => x * (max 0 (h - x) / (h + u)) ^ 2)
      (fun x => (1 / (h + u) ^ 2) * (x * (h - x) ^ 2)) (uIcc 0 h) := by
    intro x hx; rw [uIcc_of_le hh0] at hx
    dsimp only
    rw [max_eq_right (sub_nonneg.mpr hx.2)]; field_simp [hhu]
  rw [integral_congr hl_eq, intervalIntegral.integral_const_mul]
  let P : ℝ → ℝ := fun x => h ^ 2 * x ^ 2 / 2 - 2 * h * x ^ 3 / 3 + x ^ 4 / 4
  have hd : ∀ x ∈ uIcc (0 : ℝ) h, HasDerivAt P (x * (h - x) ^ 2) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hx2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      have hr := hx.mul hx
      have hf : (fun t : ℝ => t ^ 2) = fun t => t * t := by funext t; ring
      have hde : 2 * x = 1 * x + x * 1 := by ring
      rw [hf, hde]; exact hr
    have hx3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      have hr := hx2.mul hx
      have hf : (fun t : ℝ => t ^ 3) = fun t => t ^ 2 * t := by funext t; ring
      have hde : 3 * x ^ 2 = 2 * x * x + x ^ 2 * 1 := by ring
      rw [hf, hde]; exact hr
    have hx4 : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
      have hr := hx3.mul hx
      have hf : (fun t : ℝ => t ^ 4) = fun t => t ^ 3 * t := by funext t; ring
      have hde : 4 * x ^ 3 = 3 * x ^ 2 * x + x ^ 3 * 1 := by ring
      rw [hf, hde]; exact hr
    have h1 : HasDerivAt (fun t : ℝ => h ^ 2 * t ^ 2 / 2) (h ^ 2 * x) x := by
      have hf : (fun t : ℝ => h ^ 2 * t ^ 2 / 2) = fun t => h ^ 2 * t ^ 2 * (2 : ℝ)⁻¹ := by funext t; ring
      have hde : h ^ 2 * x = h ^ 2 * (2 * x) * (2 : ℝ)⁻¹ := by ring
      rw [hf, hde]; exact (hx2.const_mul (h ^ 2)).mul_const (2 : ℝ)⁻¹
    have h2 : HasDerivAt (fun t : ℝ => 2 * h * t ^ 3 / 3) (2 * h * x ^ 2) x := by
      have hf : (fun t : ℝ => 2 * h * t ^ 3 / 3) = fun t => 2 * h * t ^ 3 * (3 : ℝ)⁻¹ := by funext t; ring
      have hde : 2 * h * x ^ 2 = 2 * h * (3 * x ^ 2) * (3 : ℝ)⁻¹ := by ring
      rw [hf, hde]; exact (hx3.const_mul (2 * h)).mul_const (3 : ℝ)⁻¹
    have h3 : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := by
      have hf : (fun t : ℝ => t ^ 4 / 4) = fun t => t ^ 4 * (4 : ℝ)⁻¹ := by funext t; ring
      have hde : x ^ 3 = 4 * x ^ 3 * (4 : ℝ)⁻¹ := by ring
      rw [hf, hde]; exact hx4.mul_const (4 : ℝ)⁻¹
    have hd_tot : x * (h - x) ^ 2 = h ^ 2 * x - 2 * h * x ^ 2 + x ^ 3 := by ring
    rw [hd_tot]; exact (h1.sub h2).add h3
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 h)]
  dsimp [P]; field_simp [hhu]; ring

/-- **Key `(P)` Integral Formula**:
`12 (1 + u)² ∫_0^1 x λ₀(u, x)² (aᵢ - aᵢ² / 2) dx = contactJ u h / 2`. -/
theorem integral_contact_factor {u h : ℝ} (hu : 0 ≤ u) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    12 * (1 + u) ^ 2 * ∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2 * (fracA u h x - fracA u h x ^ 2 / 2) =
      contactJ u h / 2 := by
  have hc0 : Continuous (fun x : ℝ => x * lam0 u x ^ 2) := by unfold lam0; fun_prop
  have hcI : Continuous (fun x : ℝ => x * lamI u h x ^ 2) := by
    unfold lamI; split_ifs <;> fun_prop
  have hEq : ∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2 * (fracA u h x - fracA u h x ^ 2 / 2) =
      (1 / 2 : ℝ) * ((∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2) - (∫ x in (0 : ℝ)..1, x * lamI u h x ^ 2)) := by
    rw [← integral_sub (hc0.intervalIntegrable 0 1) (hcI.intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    by_cases h1 : x = 1
    · subst h1
      have h0 : lam0 u 1 = 0 := by simp [lam0]
      have hI : lamI u h 1 = 0 := by
        unfold lamI; split_ifs <;> simp [max_eq_left (by linarith : h - 1 ≤ 0)]
      simp [h0, hI]
    · have hl0 : lam0 u x ≠ 0 := (div_pos (by linarith [lt_of_le_of_ne hx.2 h1]) (by linarith)).ne'
      unfold fracA
      field_simp [hl0]; ring
  rw [hEq]
  have hA := integral_lam0_sq hu
  have hB := integral_lamI_sq hu hh0 hh1
  linarith

/-- Exact elementary integral identity behind the mixed-area lower bound:
`∫_0^1 (1 - q) dq = 1/2`, and for `a ∈ [0, 1]`, `∫_0^1 min a q dq = a - a² / 2`. -/
theorem integral_min_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ q in (0 : ℝ)..1, min a q = a - a ^ 2 / 2 := by
  have hc : Continuous (fun q : ℝ => min a q) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1)]
  have h1 : ∫ q in (0 : ℝ)..a, min a q = a ^ 2 / 2 := by
    have heq : EqOn (fun q => min a q) (fun q => q) (uIcc 0 a) := by
      intro q hq; rw [uIcc_of_le ha0] at hq; exact min_eq_right hq.2
    rw [integral_congr heq]
    have hd : ∀ q ∈ uIcc (0 : ℝ) a, HasDerivAt (fun t => t ^ 2 / 2) q q := by
      intro q _
      have hq : HasDerivAt (fun t : ℝ => t) 1 q := hasDerivAt_id q
      have hq2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * q) q := by
        have hr := hq.mul hq
        have hf : (fun t : ℝ => t ^ 2) = fun t => t * t := by funext t; ring
        have hde : 2 * q = 1 * q + q * 1 := by ring
        rw [hf, hde]; exact hr
      have hf : (fun t : ℝ => t ^ 2 / 2) = fun t => t ^ 2 * (2 : ℝ)⁻¹ := by funext t; ring
      rw [hf]
      exact (hq2.mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 a)]; ring
  have h2 : ∫ q in a..1, min a q = a * (1 - a) := by
    have heq : EqOn (fun q => min a q) (fun _ => a) (uIcc a 1) := by
      intro q hq; rw [uIcc_of_le ha1] at hq; exact min_eq_left hq.1
    rw [integral_congr heq, intervalIntegral.integral_const]; simp [smul_eq_mul]; ring
  rw [h1, h2]; ring

/-- **Mixed-area difference step** (finite normal-indexed form):
If `0 ≤ q_0 ≤ ... ≤ q_m = 1` partitions `[0, 1]` and at each step `|T(q_{k+1})| - |T(q_k)| ≥
∑ e ∈ E, ((1 - q_{k+1}) * ℓ e) * (g e (q_{k+1}) - g e (q_k))` (from the polygon mixed-area
formula `|B| - |C| = (1/2) ∑_n (H_B - H_C)(ℓ_B + ℓ_C)` with `ℓ_{T(q)}(n_e) ≥ (1 - q) ℓ_e`!),
then telescoping sums immediately give the Riemann-sum lower bound! -/
theorem mixed_area_telescope {ι : Type*} (E : Finset ι) (m : ℕ)
    (area : ℕ → ℝ) (q : ℕ → ℝ) (ℓ : ι → ℝ) (g : ι → ℕ → ℝ)
    (hstep : ∀ k < m,
      ∑ e ∈ E, (1 - q (k + 1)) * ℓ e * (g e (k + 1) - g e k) ≤ area (k + 1) - area k) :
    ∑ e ∈ E, ℓ e * (∑ k ∈ Finset.range m, (1 - q (k + 1)) * (g e (k + 1) - g e k)) ≤
      area m - area 0 := by
  have hsum : ∑ k ∈ Finset.range m, ∑ e ∈ E, (1 - q (k + 1)) * ℓ e * (g e (k + 1) - g e k) ≤
      ∑ k ∈ Finset.range m, (area (k + 1) - area k) :=
    Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
  rw [Finset.sum_range_sub area m] at hsum
  rw [Finset.sum_comm] at hsum
  refine le_trans ?_ hsum
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _; ring

/-- **Discrete integration-by-parts identity** connecting `∑ (1 - q_{k+1}) Δg_k` to `∑ g_k Δq_k`
when `q 0 = 0, q m = 1, g e 0 = 0`:
`∑_{k=0}^{m-1} (1 - q_{k+1}) (g(k+1) - g(k)) = ∑_{k=0}^{m-1} g(k) (q(k+1) - q(k))`! -/
theorem discrete_ibp (m : ℕ) (q g : ℕ → ℝ) (hqm : q m = 1) (hg0 : g 0 = 0) :
    ∑ k ∈ Finset.range m, (1 - q (k + 1)) * (g (k + 1) - g k) =
      ∑ k ∈ Finset.range m, g k * (q (k + 1) - q k) := by
  have hgen : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (1 - q (k + 1)) * (g (k + 1) - g k) =
        (1 - q n) * g n + ∑ k ∈ Finset.range n, g k * (q (k + 1) - q k) := by
    intro n
    induction n with
    | zero => simp [hg0]
    | succ s ihs =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ihs]
      ring
  have h := hgen m
  rw [hqm, sub_self, zero_mul, zero_add] at h
  exact h

/-- **Master `(P)` Moment Lower Bound** (for a fixed cross-section `S` at depth `u ≥ 0`
with edge lengths `ℓ e ≥ 0`, unit outer normals `n e`, support values `H e`, area `A`,
and contact choices `i_e` with `0 ≤ h_e < 1`, `p_e = ((1+u)/(1-h_e)) • y_e`):
Given `12 (1 + u)² ∫_0^1 x A(x) dx ≥ A + 12 (1 + u)² ∫_0^1 x λ₀(x)² (∑_e ℓ_e g_e(x)) dx`
where `g_e(x) ≥ (a_e(x) - a_e(x)²/2) * max 0 (⟨n_e, p_e⟩ - H_e)`:
we get `12 (1 + u)² ∫_0^1 x A(x) dx ≥ A + (1/2) ∑_e ℓ_e (J_e * max 0 (⟨n_e, p_e⟩ - H_e))`! -/
theorem contact_support_P {ι : Type*} (E : Finset ι) {u A posMom : ℝ}
    (hu : 0 ≤ u)
    (ℓ H h np : ι → ℝ)
    (hh0 : ∀ e ∈ E, 0 ≤ h e)
    (hh1 : ∀ e ∈ E, h e < 1)
    (hmom : A + 12 * (1 + u) ^ 2 *
        (∑ e ∈ E, ℓ e * (max 0 (np e - H e) *
          ∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2 * (fracA u (h e) x - fracA u (h e) x ^ 2 / 2))) ≤
      12 * (1 + u) ^ 2 * posMom) :
    A + (1 / 2 : ℝ) * ∑ e ∈ E, ℓ e * (contactJ u (h e) * max 0 (np e - H e)) ≤
      12 * (1 + u) ^ 2 * posMom := by
  have heq : 12 * (1 + u) ^ 2 *
      (∑ e ∈ E, ℓ e * (max 0 (np e - H e) *
        ∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2 * (fracA u (h e) x - fracA u (h e) x ^ 2 / 2))) =
      (1 / 2 : ℝ) * ∑ e ∈ E, ℓ e * (contactJ u (h e) * max 0 (np e - H e)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hfac := integral_contact_factor hu (hh0 e he) (hh1 e he)
    calc 12 * (1 + u) ^ 2 * (ℓ e * (max 0 (np e - H e) *
          ∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2 * (fracA u (h e) x - fracA u (h e) x ^ 2 / 2)))
        = ℓ e * (max 0 (np e - H e) *
          (12 * (1 + u) ^ 2 *
            ∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2 * (fracA u (h e) x - fracA u (h e) x ^ 2 / 2))) := by ring
      _ = ℓ e * (max 0 (np e - H e) * (contactJ u (h e) / 2)) := by rw [hfac]
      _ = 1 / 2 * (ℓ e * (contactJ u (h e) * max 0 (np e - H e))) := by ring
  linarith

/-- **Translation-Invariant Support Certificate Soundness** (`v13_593_closure/THEORY.md`, end of `(P)`):
If `H̄ e ≥ H e`, `ξ ≥ 0`, `∑ ℓ_e n_e = 0`, `∑ ℓ_e H_e = 2 A`, `J_e ≥ 0`, and for every edge `e`:
`ξ * H̄ e + ⟨n_e, d⟩ ≤ max 0 (J_e * (np_e - H̄ e))`,
then `A + (1/2) ∑ ℓ_e max 0 (J_e * (np_e - H_e)) ≥ (1 + ξ) * A`! -/
theorem contact_translation_cert {ι : Type*} (E : Finset ι)
    {A ξ : ℝ} (hξ : 0 ≤ ξ)
    (ℓ H Hbar J np nd : ι → ℝ)
    (hℓ_nn : ∀ e ∈ E, 0 ≤ ℓ e)
    (hJ_nn : ∀ e ∈ E, 0 ≤ J e)
    (hH_le : ∀ e ∈ E, H e ≤ Hbar e)
    (hbal : ∑ e ∈ E, ℓ e * nd e = 0)
    (harea : ∑ e ∈ E, ℓ e * H e = 2 * A)
    (hcert : ∀ e ∈ E, ξ * Hbar e + nd e ≤ max 0 (J e * (np e - Hbar e))) :
    (1 + ξ) * A ≤ A + (1 / 2 : ℝ) * ∑ e ∈ E, ℓ e * max 0 (J e * (np e - H e)) := by
  have hpoint : ∀ e ∈ E, ξ * H e + nd e ≤ max 0 (J e * (np e - H e)) := by
    intro e he
    have h1 : ξ * H e ≤ ξ * Hbar e := mul_le_mul_of_nonneg_left (hH_le e he) hξ
    have h2 : max 0 (J e * (np e - Hbar e)) ≤ max 0 (J e * (np e - H e)) :=
      max_le_max_left 0 (mul_le_mul_of_nonneg_left (sub_le_sub_left (hH_le e he) _) (hJ_nn e he))
    exact (by linarith [hcert e he, h1, h2])
  have hsum : ∑ e ∈ E, ℓ e * (ξ * H e + nd e) ≤
      ∑ e ∈ E, ℓ e * max 0 (J e * (np e - H e)) :=
    Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hpoint e he) (hℓ_nn e he)
  have hlhs : ∑ e ∈ E, ℓ e * (ξ * H e + nd e) = 2 * ξ * A := by
    have : (fun e => ℓ e * (ξ * H e + nd e)) = fun e => ξ * (ℓ e * H e) + ℓ e * nd e := by
      funext e; ring
    rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, harea, hbal]
    ring
  linarith

/-- `contactJ u h ≥ 0` (in fact `> 0`) for all `u ≥ 0` and `0 ≤ h < 1`. -/
theorem contactJ_nonneg {u h : ℝ} (hu : 0 ≤ u) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    0 ≤ contactJ u h := by
  unfold contactJ
  split_ifs with hz
  · norm_num
  · have hhp : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hz)
    have hden : 0 < h + u := by linarith
    have hle : h ^ 2 * (1 + u) ≤ h + u := by
      have h1 : 0 ≤ h * (1 - h) := mul_nonneg hhp.le (by linarith)
      have h2 : 0 ≤ u * (1 - h ^ 2) := mul_nonneg hu (by nlinarith)
      linarith
    have hsq : h ^ 4 * (1 + u) ^ 2 ≤ (h + u) ^ 2 := by
      have h1 : (h ^ 2 * (1 + u)) ^ 2 ≤ (h + u) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      have h2 : (h ^ 2 * (1 + u)) ^ 2 = h ^ 4 * (1 + u) ^ 2 := by ring
      linarith
    linarith [(div_le_one (sq_pos_of_pos hden)).mpr hsq]

/-- **Combined `(P)` + Translation-Invariant Certificate Theorem**:
directly connects `contact_support_P` (`J * max 0 (np - H)`) to `contact_translation_cert`
(`max 0 (J * (np - Hbar))`) via `contactJ_nonneg`. -/
theorem contact_support_cert_P {ι : Type*} (E : Finset ι) {u A ξ posMom : ℝ}
    (hu : 0 ≤ u) (hξ : 0 ≤ ξ)
    (ℓ H Hbar h np nd : ι → ℝ)
    (hℓ_nn : ∀ e ∈ E, 0 ≤ ℓ e)
    (hh0 : ∀ e ∈ E, 0 ≤ h e)
    (hh1 : ∀ e ∈ E, h e < 1)
    (hH_le : ∀ e ∈ E, H e ≤ Hbar e)
    (hbal : ∑ e ∈ E, ℓ e * nd e = 0)
    (harea : ∑ e ∈ E, ℓ e * H e = 2 * A)
    (hcert : ∀ e ∈ E, ξ * Hbar e + nd e ≤ max 0 (contactJ u (h e) * (np e - Hbar e)))
    (hmom : A + 12 * (1 + u) ^ 2 *
        (∑ e ∈ E, ℓ e * (max 0 (np e - H e) *
          ∫ x in (0 : ℝ)..1, x * lam0 u x ^ 2 * (fracA u (h e) x - fracA u (h e) x ^ 2 / 2))) ≤
      12 * (1 + u) ^ 2 * posMom) :
    (1 + ξ) * A ≤ 12 * (1 + u) ^ 2 * posMom := by
  have hJ_nn : ∀ e ∈ E, 0 ≤ contactJ u (h e) :=
    fun e he => contactJ_nonneg hu (hh0 e he) (hh1 e he)
  have h1 := contact_support_P E hu ℓ H h np hh0 hh1 hmom
  have h2 := contact_translation_cert E hξ ℓ H Hbar (fun e => contactJ u (h e)) np nd
    hℓ_nn hJ_nn hH_le hbal harea hcert
  have hsum_eq : ∑ e ∈ E, ℓ e * max 0 (contactJ u (h e) * (np e - H e)) =
      ∑ e ∈ E, ℓ e * (contactJ u (h e) * max 0 (np e - H e)) := by
    apply Finset.sum_congr rfl
    intro e he
    congr 1
    by_cases hpos : 0 ≤ np e - H e
    · rw [max_eq_right hpos, max_eq_right (mul_nonneg (hJ_nn e he) hpos)]
    · push Not at hpos
      rw [max_eq_left hpos.le, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (hJ_nn e he) hpos.le)]
  linarith

end Lean13.ContactSupport

#print axioms Lean13.ContactSupport.fracA_mem_Icc
#print axioms Lean13.ContactSupport.contactJ_nonneg
#print axioms Lean13.ContactSupport.contact_axial_interp_below
#print axioms Lean13.ContactSupport.contact_axial_interp_above
#print axioms Lean13.ContactSupport.integral_lam0_sq
#print axioms Lean13.ContactSupport.integral_lamI_sq
#print axioms Lean13.ContactSupport.integral_contact_factor
#print axioms Lean13.ContactSupport.integral_min_eq
#print axioms Lean13.ContactSupport.mixed_area_telescope
#print axioms Lean13.ContactSupport.discrete_ibp
#print axioms Lean13.ContactSupport.contact_support_P
#print axioms Lean13.ContactSupport.contact_translation_cert
#print axioms Lean13.ContactSupport.contact_support_cert_P
