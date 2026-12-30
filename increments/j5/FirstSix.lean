import SixSpikes
import FirstSixCert
import ThreeLargest
import NegativeIndex
import Gershgorin
import Schmidt

/-! Full assembly of `a22886` Section 8, Theorem `thm:first` ("Three equal last eigenvalues /
Gaps among the first six positions"): no `Joint.ContactPair V u x` with `x 6 = x 7 ∧ x 7 = x 8`
can exist, conditional only on the explicit first-row projection bound `SixProjectionHyp`
(`10/13 < μ → 0.82 ≤ p` at a top eigenvector of `revA (orbit V u)`).

Every other ingredient is fully proved in Lean 4.33.1 with zero `sorry` and zero `native_decide`:
- `SixForms.lean` (`lem:forms`, `lem:admissible`, `fixedSix_admissible`)
- `SixKernel.lean` (`lem:cap`, `lem:product`, `lem:six-kernel`, `six_common_to_target`)
- `SixSpikes.lean` (`lem:remainder`, `lem:spikes`, `lem:five-gap`)
- `FirstSixChecker.lean` + `FirstSixCert.lean` (`lem:six-check`, all 69 profiles by kernel `rfl`)
- `ThreeLargest.lean` (`lem:three`), `NegativeIndex.lean` (`lem:five`), `JointContact.lean`. -/
noncomputable section
open Matrix Set
open scoped ComplexConjugate BigOperators Kronecker
namespace Qutrit.FirstSixAssembly
open Qutrit Qutrit.Wick Qutrit.Fourth Qutrit.Six Qutrit.FirstSix Qutrit.FirstSix.Cert

/-! ### 1. Projection bound interface (first row of `thm:projection` for `G ⊆ {1..6}`) -/

/-- First row of `a22886` Theorem `thm:projection` (`eq:projection`, `G ⊆ {1..6}`):
at a contact pair with `x 6 = x 7 = x 8`, if `μ > 10/13` is an eigenvalue of `revA (orbit V u)`
with unit eigenvector `ψ` whose ordered Schmidt coefficients are `s 0 ≥ s 1 ≥ s 2 ≥ 0`,
then `0.82 ≤ s 0 ^ 2`. -/
def SixProjectionHyp (V : Frame) (u _x : Spec) : Prop :=
  ∀ (μ : ℝ) (ψ : Ix → ℂ),
    10 / 13 < μ →
    star ψ ⬝ᵥ ψ = 1 →
    revA (orbit V u) *ᵥ ψ = (μ : ℂ) • ψ →
    ∀ (a b : Tri → LocalVec) (s : Tri → ℝ),
      Schmidt.iso a → Schmidt.iso b → Antitone s → (∀ i, 0 ≤ s i) →
      (∑ i, s i ^ 2) = 1 → ψ = ∑ i, s i • productVec (a i) (b i) →
      0.82 ≤ s 0 ^ 2

/-! ### 2. Active kernel ordering (`lem:rays`) and prefix formulas (`eq:pure`) -/

/-- Scale invariance of `Joint.Balanced`. -/
theorem balanced_scale {V : Frame} {u x : Spec} (hbal : Joint.Balanced V u x) (c : ℝ) :
    Joint.Balanced V u (c • x) := by
  have hmul : (c • x) * u = c • (x * u) := by
    funext i; simp [Pi.smul_apply, Pi.mul_apply, mul_assoc]
  rw [Joint.Balanced, hmul, orbit_scale]
  have hA : marginalA (c • orbit V (x * u)) = c • marginalA (orbit V (x * u)) := by
    ext i j
    simp only [marginalA, Wick.sub, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  have hB : marginalB (c • orbit V (x * u)) = c • marginalB (orbit V (x * u)) := by
    ext i j
    simp only [marginalB, Wick.sub, Matrix.sum_apply, Matrix.of_apply,
      Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [hA, hB, hbal.1, hbal.2]
  simp

/-- `H lam d e` for `(d, e) ∈ {(5, 6), (6, 5)}` has ordered kernel vector `1 ≥ p 1 ≥ p 2 ≥ 0`. -/
theorem kernel_ordered {lam : Spec} (hf : Feasible lam) (hs : lam 7 < lam 0)
    {d e : Fin 9} (hde : (d = 5 ∧ e = 6) ∨ (d = 6 ∧ e = 5))
    {p : V} (hker : H lam d e *ᵥ p = 0) (hp0 : p 0 = 1) :
    0 ≤ p 2 ∧ p 2 ≤ p 1 ∧ p 1 ≤ 1 := by
  have hpsd : (H lam d e).PosSemidef := by
    rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hf.2.2.1
    · exact hf.2.2.2
  have hd1 : (1 : Fin 9) ≤ d := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have ha_pos : 0 < lam 0 - lam 7 := sub_pos.mpr hs
  have hb_nn : 0 ≤ lam 1 - lam d := sub_nonneg.mpr (hf.1 hd1)
  have hc_nn : 0 ≤ lam 2 - lam 4 := sub_nonneg.mpr (hf.1 (by decide))
  -- Step 1: `|p|` is also in the kernel, hence `p = |p|` by `ker_first`.
  let q : V := fun i => |p i|
  have hq0 : q 0 = 1 := by simp [q, hp0]
  have hqp_quad : quad (H lam d e) q ≤ quad (H lam d e) p := by
    have hdiff : quad (H lam d e) q - quad (H lam d e) p =
        2 * (lam 7 - lam 0) * (|p 0| * |p 1| - p 0 * p 1) +
        2 * (lam d - lam 1) * (|p 0| * |p 2| - p 0 * p 2) +
        2 * (lam 4 - lam 2) * (|p 1| * |p 2| - p 1 * p 2) := by
      simp only [quad, H, mulVec, dotProduct, Fin.sum_univ_three, q, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, sq_abs]
      have h0 : |p 0| * |p 0| = p 0 * p 0 := abs_mul_abs_self (p 0)
      have h1 : |p 1| * |p 1| = p 1 * p 1 := abs_mul_abs_self (p 1)
      have h2 : |p 2| * |p 2| = p 2 * p 2 := abs_mul_abs_self (p 2)
      linear_combination 2 * lam 8 * h0 + 2 * lam e * h1 + 2 * lam 3 * h2
    have h01 : p 0 * p 1 ≤ |p 0| * |p 1| := by rw [← abs_mul]; exact le_abs_self _
    have h02 : p 0 * p 2 ≤ |p 0| * |p 2| := by rw [← abs_mul]; exact le_abs_self _
    have h12 : p 1 * p 2 ≤ |p 1| * |p 2| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith
  have hp_quad : quad (H lam d e) p = 0 := by simp [quad, hker]
  have hq_quad : quad (H lam d e) q = 0 :=
    le_antisymm (hqp_quad.trans_eq hp_quad) ((psd_iff hpsd.1).mp hpsd q)
  have hq_ker : H lam d e *ᵥ q = 0 := by
    have := (hpsd.dotProduct_mulVec_zero_iff q).mp (by simpa [quad, star_trivial] using hq_quad)
    exact this
  have hqp_eq : q - p = 0 := by
    apply ker_first hf hs hd1 (q - p)
    · rw [mulVec_sub, hq_ker, hker, sub_self]
    · simp [hq0, hp0]
  have hp_eq_q : p = q := (sub_eq_zero.mp hqp_eq).symm
  have hv_nn : 0 ≤ p 1 := by rw [hp_eq_q]; exact abs_nonneg _
  have hw_nn : 0 ≤ p 2 := by rw [hp_eq_q]; exact abs_nonneg _
  -- Step 2: Subtract rows to get `w ≤ v ≤ 1`.
  have hr0 := congrFun hker 0
  have hr1 := congrFun hker 1
  have hr2 := congrFun hker 2
  simp only [H, mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, hp0, mul_one,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hr0 hr1 hr2
  have hlam8_pos : 0 < lam 8 := bottom_pos hf hs
  have he8 : lam 8 ≤ lam e := hf.1 (Fin.le_last e)
  have h3e : lam e ≤ lam 3 := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hf.1 (by decide)
  have hab : lam 1 - lam d ≤ lam 0 - lam 7 := by
    have h01 := hf.1 (show (0 : Fin 9) ≤ 1 by decide)
    have hd7 : lam 7 ≤ lam d := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hf.1 (by decide)
    linarith
  have hbc : lam 2 - lam 4 ≤ lam 1 - lam d := by
    have h12 := hf.1 (show (1 : Fin 9) ≤ 2 by decide)
    have h4d : lam d ≤ lam 4 := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hf.1 (by decide)
    linarith
  refine ⟨hw_nn, ?_, ?_⟩
  · -- `w ≤ v`: `(2*lam e + c)*v - (2*lam 3 + c)*w = a - b ≥ 0`
    have hdiff : (2 * lam e + (lam 2 - lam 4)) * p 1 - (2 * lam 3 + (lam 2 - lam 4)) * p 2 =
        (lam 0 - lam 7) - (lam 1 - lam d) := by linarith
    nlinarith
  · -- `v ≤ 1`: `(2*lam 8 + a) - (2*lam e + a)*v = (b - c)*w ≥ 0`
    have hdiff : (2 * lam 8 + (lam 0 - lam 7)) - (2 * lam e + (lam 0 - lam 7)) * p 1 =
        ((lam 1 - lam d) - (lam 2 - lam 4)) * p 2 := by linarith
    nlinarith

/-- For `lam 5 ≥ lam 6 = 1`, an active kernel `(1, v, w)` of `H lam 5 6` has `w ≤ v^2`,
and an active kernel of `H lam 6 5` has `v^2 ≤ w` (when `lam 5 > lam 6`, or both equal when tied). -/
theorem kernel_parabola_7 {lam : Spec} (hf : Feasible lam) (h56 : lam 6 < lam 5)
    {v w : ℝ} (hker : H lam 5 6 *ᵥ ![1, v, w] = 0) : w ≤ v ^ 2 := by
  have hpsd : 0 ≤ quad (H lam 6 5) ![1, v, w] := (psd_iff hf.2.2.2.1).mp hf.2.2.2 ![1, v, w]
  have hq0 : quad (H lam 5 6) ![1, v, w] = 0 := by simp [quad, hker]
  have hdiff : quad (H lam 6 5) ![1, v, w] - quad (H lam 5 6) ![1, v, w] =
      2 * (lam 5 - lam 6) * (v ^ 2 - w) := by
    simp only [quad, H, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  nlinarith

theorem kernel_parabola_6 {lam : Spec} (hf : Feasible lam) (h56 : lam 6 < lam 5)
    {v w : ℝ} (hker : H lam 6 5 *ᵥ ![1, v, w] = 0) : v ^ 2 ≤ w := by
  have hpsd : 0 ≤ quad (H lam 5 6) ![1, v, w] := (psd_iff hf.2.2.1.1).mp hf.2.2.1 ![1, v, w]
  have hq0 : quad (H lam 6 5) ![1, v, w] = 0 := by simp [quad, hker]
  have hdiff : quad (H lam 5 6) ![1, v, w] - quad (H lam 6 5) ![1, v, w] =
      2 * (lam 5 - lam 6) * (w - v ^ 2) := by
    simp only [quad, H, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  nlinarith

/-- Type D bilinear identity: if `lam 6 < lam 5` and `(1, v, w)` kills `H lam 6 5`
while `(1, V, W)` kills `H lam 5 6`, then `W = 2 * v * V - w`. -/
theorem kernel_typeD_relation {lam : Spec} (h56 : lam 6 < lam 5)
    {v w V W : ℝ}
    (hker6 : H lam 6 5 *ᵥ ![1, v, w] = 0)
    (hker7 : H lam 5 6 *ᵥ ![1, V, W] = 0) :
    W = 2 * v * V - w := by
  let s6 : Qutrit.V := ![1, v, w]
  let s7 : Qutrit.V := ![1, V, W]
  have h1 : s7 ⬝ᵥ (H lam 6 5 *ᵥ s6) = 0 := by simp [s6, hker6]
  have h2 : s7 ⬝ᵥ (H lam 5 6 *ᵥ s6) = 0 := by
    have hsym : (H lam 5 6)ᵀ = H lam 5 6 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    calc s7 ⬝ᵥ (H lam 5 6 *ᵥ s6)
        = (s7 ᵥ* H lam 5 6) ⬝ᵥ s6 := dotProduct_mulVec s7 (H lam 5 6) s6
      _ = (s7 ᵥ* (H lam 5 6)ᵀ) ⬝ᵥ s6 := by rw [hsym]
      _ = (H lam 5 6 *ᵥ s7) ⬝ᵥ s6 := by rw [vecMul_transpose]
      _ = 0 := by simp [s7, hker7]
  have hdiff : s7 ⬝ᵥ (H lam 5 6 *ᵥ s6) - s7 ⬝ᵥ (H lam 6 5 *ᵥ s6) =
      (lam 5 - lam 6) * (w - 2 * v * V + W) := by
    simp only [s6, s7, H, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  nlinarith

/-- Evaluation of `normal` on `(1 : Spec)`. -/
theorem normal_one (d e : Fin 9) {p : V} (hp0 : p 0 = 1) :
    normal d e p (1 : Spec) = 1 := by
  have hden : (2 * (p ⬝ᵥ p)) ≠ 0 := (normal_den hp0).ne'
  change quad (H (1 : Spec) d e) p / (2 * (p ⬝ᵥ p)) = 1
  rw [div_eq_one_iff_eq hden]
  simp only [quad, H, mulVec, dotProduct, Fin.sum_univ_three, Pi.one_apply, sub_self,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Exact formula for `-normal 5 6 ![1, v, w] (headVec k)`. -/
theorem neg_normal_56_headVec (v w : ℝ) (k : Fin 8) :
    -normal 5 6 ![1, v, w] (headVec k) =
      if k.val = 5 then (v - w ^ 2) / (1 + v ^ 2 + w ^ 2)
      else prefixF v w k.val := by
  have hden : (0 : ℝ) < 1 + v ^ 2 + w ^ 2 := by positivity
  have hden2 : 2 * ((![1, v, w] : Qutrit.V) ⬝ᵥ ![1, v, w]) = 2 * (1 + v ^ 2 + w ^ 2) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  change -(quad (H (headVec k) 5 6) ![1, v, w] / (2 * ((![1, v, w] : Qutrit.V) ⬝ᵥ ![1, v, w]))) = _
  rw [hden2]
  fin_cases k <;>
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.mk_eq_mk,
      prefixF, quad, H, headVec, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    (norm_num; field_simp [hden.ne']; ring)

/-- Exact formula for `-normal 6 5 ![1, v, w] (headVec k)`. -/
theorem neg_normal_65_headVec (v w : ℝ) (k : Fin 8) :
    -normal 6 5 ![1, v, w] (headVec k) =
      if k.val = 5 then (v + w - v ^ 2 - w ^ 2) / (1 + v ^ 2 + w ^ 2)
      else prefixF v w k.val := by
  have hden : (0 : ℝ) < 1 + v ^ 2 + w ^ 2 := by positivity
  have hden2 : 2 * ((![1, v, w] : Qutrit.V) ⬝ᵥ ![1, v, w]) = 2 * (1 + v ^ 2 + w ^ 2) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  change -(quad (H (headVec k) 6 5) ![1, v, w] / (2 * ((![1, v, w] : Qutrit.V) ⬝ᵥ ![1, v, w]))) = _
  rw [hden2]
  fin_cases k <;>
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.mk_eq_mk,
      prefixF, quad, H, headVec, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    (norm_num; field_simp [hden.ne']; ring)

/-- For `(v, w)` with `w ≤ v^2`, `-normal 5 6 ![1, v, w] (headVec k) = prefixF v w k.val`. -/
theorem neg_normal_56_eq_prefixF {v w : ℝ} (h : w ≤ v ^ 2) (k : Fin 8) :
    -normal 5 6 ![1, v, w] (headVec k) = prefixF v w k.val := by
  rw [neg_normal_56_headVec]
  split_ifs with hk
  · rw [hk]; unfold prefixF
    have hden : (0 : ℝ) < 1 + v ^ 2 + w ^ 2 := by positivity
    exact (max_eq_left (div_le_div_of_nonneg_right (by linarith) hden.le)).symm
  · rfl

/-- For `(v, w)` with `v^2 ≤ w`, `-normal 6 5 ![1, v, w] (headVec k) = prefixF v w k.val`. -/
theorem neg_normal_65_eq_prefixF {v w : ℝ} (h : v ^ 2 ≤ w) (k : Fin 8) :
    -normal 6 5 ![1, v, w] (headVec k) = prefixF v w k.val := by
  rw [neg_normal_65_headVec]
  split_ifs with hk
  · rw [hk]; unfold prefixF
    have hden : (0 : ℝ) < 1 + v ^ 2 + w ^ 2 := by positivity
    exact (max_eq_right (div_le_div_of_nonneg_right (by linarith) hden.le)).symm
  · rfl

/-- `price (headVec k) u = -negPref u (k.val + 1)`. -/
theorem price_headVec_eq_neg_negPref (u : Spec) (k : Fin 8) :
    price (headVec k) u = -negPref u (k.val + 1) := by
  unfold price headVec negPref
  rw [neg_neg]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val ≤ k.val
  · have hlt : j.val < k.val + 1 := by omega
    simp [hj, hlt]
  · have hlt : ¬(j.val < k.val + 1) := by omega
    simp [hj, hlt]

/-- `NoDom G v w` holds for any active kernel `(1, v, w)` of `lam` whose gap list is `G`. -/
theorem noDom_of_active {lam : Spec} (hf : Feasible lam) {G : List Nat}
    (hG_ne : G ≠ [])
    (hG_ok : ∀ k ∈ G, 1 ≤ k ∧ k ≤ 8)
    (hG_zero : ∀ j : Fin 8, (j.val + 1) ∉ G → gap lam j = 0)
    (hG_pos : ∀ k ∈ G, ∀ h : k - 1 < 8, 0 < gap lam ⟨k - 1, h⟩)
    {d e : Fin 9} {v w : ℝ}
    (hker : H lam d e *ᵥ ![1, v, w] = 0)
    (hpref : ∀ k : Fin 8, -normal d e ![1, v, w] (headVec k) ≤ prefixF v w k.val) :
    NoDom G v w := by
  intro i j _ _
  let v' : ℝ := (i : ℝ) / 16
  let w' : ℝ := (j : ℝ) / 16
  by_contra hlt
  push Not at hlt
  -- Pick whichever test (`5,6` or `6,5`) realizes `prefixF v' w'` at all positions including `5`.
  have hex_row : ∃ r : Row, 0 ≤ r lam ∧ r (1 : Spec) = 1 ∧
      ∀ k : Fin 8, -r (headVec k) = prefixF v' w' k.val := by
    by_cases hpar : w' ≤ v' ^ 2
    · refine ⟨normal 5 6 ![1, v', w'], ?_, normal_one 5 6 rfl, neg_normal_56_eq_prefixF hpar⟩
      exact div_nonneg ((psd_iff hf.2.2.1.1).mp hf.2.2.1 _) (normal_den (p := ![1, v', w']) rfl).le
    · refine ⟨normal 6 5 ![1, v', w'], ?_, normal_one 6 5 rfl,
        neg_normal_65_eq_prefixF (le_of_not_ge hpar)⟩
      exact div_nonneg ((psd_iff hf.2.2.2.1).mp hf.2.2.2 _) (normal_den (p := ![1, v', w']) rfl).le
  obtain ⟨r, hr_nn, hr1, hrk⟩ := hex_row
  have h0 : normal d e ![1, v, w] lam = 0 := by simp [normal, quad, hker]
  have hdiff_nn : 0 ≤ r lam - normal d e ![1, v, w] lam := by linarith
  have hexp : r lam - normal d e ![1, v, w] lam =
      ∑ k : Fin 8, gap lam k * ((-normal d e ![1, v, w] (headVec k)) - prefixF v' w' k.val) := by
    conv_lhs => rw [gap_expansion lam]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hr1,
      normal_one d e (p := ![1, v, w]) rfl, mul_one, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hrk k
    rw [← mul_sub]; congr 1; linarith
  have hterm_le (k : Fin 8) :
      gap lam k * ((-normal d e ![1, v, w] (headVec k)) - prefixF v' w' k.val) ≤ 0 := by
    by_cases hm : (k.val + 1) ∈ G
    · have hlt_k := hlt (k.val + 1) hm
      have hle_k := hpref k
      have hgn : 0 ≤ gap lam k := gap_nn hf k
      simp only [Nat.add_sub_cancel] at hlt_k
      nlinarith
    · rw [hG_zero k hm, zero_mul]
  obtain ⟨k0, hk0_mem⟩ := List.exists_mem_of_ne_nil G hG_ne
  have hk0_ok := hG_ok k0 hk0_mem
  let j0 : Fin 8 := ⟨k0 - 1, by omega⟩
  have hlt0 : gap lam j0 * ((-normal d e ![1, v, w] (headVec j0)) - prefixF v' w' j0.val) < 0 := by
    have hg0 : 0 < gap lam j0 := hG_pos k0 hk0_mem (by omega)
    have hlt_k := hlt k0 hk0_mem
    have hle_k := hpref j0
    have hj0v : j0.val = k0 - 1 := rfl
    rw [hj0v] at hle_k ⊢
    nlinarith
  have hsum_neg :
      ∑ k : Fin 8, gap lam k * ((-normal d e ![1, v, w] (headVec k)) - prefixF v' w' k.val) < 0 :=
    Finset.sum_neg' (fun k _ => hterm_le k) ⟨j0, Finset.mem_univ j0, hlt0⟩
  linarith

/-! ### 3. Leading-product bound `zProduct μ p ≤ u 8` and `lem_six_target` contradiction -/

/-- For any block-positive trace-1 Hermitian `W = orbit V u`, every eigenvalue of `revA W`
is at least `-1/2` (by `PositiveRay.positive_endpoint`). -/
theorem revA_eigenvalue_ge_neg_half {V : Frame} {u : Spec} (hw : Joint.Witness V u) :
    let hrev : (revA (orbit V u)).IsHermitian := by
      have hpt := (ptB_blockPositive_iff.mpr (orbit_positive hw.2.2.2)).1
      rw [← transpose_transpose (revA (orbit V u)), ← ptB_eq_revA_transpose]
      ext a b; simpa [conjTranspose_apply, transpose_apply] using hpt.apply b a
    ∀ i : Ix, -(1 / 2 : ℝ) ≤ hrev.eigenvalues i := by
  intro hrev i
  let ψ : Ix → ℂ := (hrev.eigenvectorUnitary : Big).col i
  have hψ_unit : star ψ ⬝ᵥ ψ = 1 := by
    have hU1 := hrev.eigenvectorUnitary.property.1
    have := congrArg (fun M : Big => M i i) hU1
    simpa [ψ, Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct, one_apply] using this
  have hψ_eig : (star ψ ⬝ᵥ (revA (orbit V u) *ᵥ ψ)).re = hrev.eigenvalues i := by
    have hraw := hrev.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    have h := congrArg (fun M : Big => (M i i).re) hraw
    simp [diagonal_apply_eq] at h
    rw [← h]
    congr 1
    simp [ψ, Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hmass : mass ψ = 1 := by
    change ∑ b : Tri, ∑ a : Tri, ψ (a, b) * (starRingEnd ℂ) (ψ (a, b)) = 1
    rw [Finset.sum_comm]
    have h1 : ∑ a : Tri, ∑ b : Tri, ψ (a, b) * (starRingEnd ℂ) (ψ (a, b)) = star ψ ⬝ᵥ ψ := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [h1, hψ_unit]
  have hsep : Sep (1 + (2 : ℝ) • outer ψ) := positive_endpoint ψ hmass
  have hrev_bp : BlockPositive (revA (orbit V u)) := by
    have hpt := ptB_blockPositive_iff.mpr (orbit_positive hw.2.2.2)
    have heq : revA (orbit V u) = (ptB (orbit V u))ᵀ := by
      rw [ptB_eq_revA_transpose, transpose_transpose]
    rw [heq]
    refine ⟨hrev, fun a b => ?_⟩
    have h := hpt.2 (star a) (star b)
    have hket : ket (star a) (star b) = star (ket a b) := by
      ext ⟨p, q⟩; simp [ket]
    have hq : star (ket a b) ⬝ᵥ ((ptB (orbit V u))ᵀ *ᵥ ket a b) =
        star (ket (star a) (star b)) ⬝ᵥ (ptB (orbit V u) *ᵥ ket (star a) (star b)) := by
      rw [hket, star_star, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hq]; exact h
  have hpos_prod : PositiveOnProducts (pairing (revA (orbit V u))) := by
    intro a b
    have h := hrev_bp.2 a b
    have heq : pairing (revA (orbit V u)) (outer (productVec a b)) =
        (star (ket a b) ⬝ᵥ (revA (orbit V u) *ᵥ ket a b)).re := by
      change ((revA (orbit V u) * outer (productVec a b)).trace).re = _
      congr 1
      simp only [outer, productVec, ket, Matrix.trace, diag_apply,
        Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul, star_mul']
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [heq]; exact h
  have heval := hsep.evaluate hpos_prod
  have htr1 : pairing (revA (orbit V u)) 1 = 1 := by
    change ((revA (orbit V u) * 1).trace).re = 1
    have hrev_tr : (revA (orbit V u)).trace = (orbit V u).trace := by
      simp [revA, Matrix.trace, diag_apply]
    rw [Matrix.mul_one, hrev_tr, orbit_trace hw.1, hw.2.2.1, Complex.ofReal_one, Complex.one_re]
  have hout : pairing (revA (orbit V u)) (outer ψ) = (star ψ ⬝ᵥ (revA (orbit V u) *ᵥ ψ)).re := by
    change ((revA (orbit V u) * outer ψ).trace).re = _
    congr 1
    simp only [outer, Matrix.trace, diag_apply, Matrix.mul_apply,
      vecMulVec_apply, Pi.star_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [map_add, map_smul, smul_eq_mul, htr1, hout, hψ_eig] at heval
  linarith

private theorem tr2_revA_eq (M : Big) : tr2 (revA M) = tr2 M := by
  simp only [tr2, Matrix.trace, diag_apply, Matrix.mul_apply, revA, of_apply,
    Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext c
    rw [Finset.sum_comm]

private theorem revA_trace_eq (M : Big) : (revA M).trace = M.trace := by
  simp [revA, Matrix.trace, diag_apply]

set_option maxHeartbeats 800000 in
/-- Contradiction from `eq:six-target` + `u 8 < 0.603` + `SixProjectionHyp` (combines
`lem:cap`, `lem:product` / `conditional_leading_product`, and `lem_six_target_from_eig`). -/
theorem contradiction_from_target {V : Frame} {u x : Spec}
    (hw : Joint.Witness V u) (hsq : squareSum u < 1)
    (hM : u 8 < 0.603)
    (htarget : let t := squareSum u; let r : ℝ := 100 / 169
      r ^ 2 + (t - r) ^ 2 < (tr4 (revA (orbit V u))).re)
    (hproj : SixProjectionHyp V u x) : False := by
  have hrev_h : (revA (orbit V u)).IsHermitian := by
    have hpt := (ptB_blockPositive_iff.mpr (orbit_positive hw.2.2.2)).1
    rw [← transpose_transpose (revA (orbit V u)), ← ptB_eq_revA_transpose]
    ext a b; simpa [conjTranspose_apply, transpose_apply] using hpt.apply b a
  let d : Ix → ℝ := hrev_h.eigenvalues
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  set μmax := d i0
  have hd_lo : ∀ i : Ix, -(1 / 2 : ℝ) ≤ d i := revA_eigenvalue_ge_neg_half hw
  by_cases hμ_small : μmax ≤ 10 / 13
  · -- Case 1: all `|d i| ≤ 10/13`, direct contradiction from `lem_cap` on `e_i = d_i^2 ≤ 100/169`.
    let e : Ix → ℝ := fun i => d i ^ 2
    have he0 (i : Ix) : 0 ≤ e i := sq_nonneg _
    have her (i : Ix) : e i ≤ 100 / 169 := by
      have hab : |d i| ≤ 10 / 13 := abs_le.mpr ⟨by linarith [hd_lo i],
        (hi0_max i (Finset.mem_univ i)).trans hμ_small⟩
      have hsq' : |d i| ^ 2 ≤ (10 / 13 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hsq'; dsimp only [e]; linarith
    have hU2 : (hrev_h.eigenvectorUnitary : Big) * (hrev_h.eigenvectorUnitary : Big)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using hrev_h.eigenvectorUnitary.property.2
    have hraw := hrev_h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    have hsq2 : (hrev_h.eigenvectorUnitary : Big)ᴴ *
        (revA (orbit V u) * revA (orbit V u)) * (hrev_h.eigenvectorUnitary : Big) =
        diagonal (fun i => ((e i : ℝ) : ℂ)) := by
      have hx : (hrev_h.eigenvectorUnitary : Big)ᴴ *
          (revA (orbit V u) * revA (orbit V u)) * (hrev_h.eigenvectorUnitary : Big) =
          ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
          (hrev_h.eigenvectorUnitary : Big)) *
          ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
          (hrev_h.eigenvectorUnitary : Big)) := by
        calc _ = (hrev_h.eigenvectorUnitary : Big)ᴴ *
              (revA (orbit V u) * ((hrev_h.eigenvectorUnitary : Big) *
                (hrev_h.eigenvectorUnitary : Big)ᴴ) * revA (orbit V u)) *
              (hrev_h.eigenvectorUnitary : Big) := by rw [hU2, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hx, hraw, diagonal_mul_diagonal]
      ext a b; simp [diagonal_apply, sq, d, e]
    have hsum_e : ∑ i : Ix, e i = squareSum u := by
      have htr2 : (revA (orbit V u) * revA (orbit V u)).trace.re = squareSum u := by
        change (tr2 (revA (orbit V u))).re = squareSum u
        rw [tr2_revA_eq, orbit_tr2 hw.1]
      have ht := congrArg (fun M : Big => M.trace.re) hsq2
      rw [trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum] at ht
      simp only [Complex.ofReal_re] at ht
      exact ht.symm.trans htr2
    have hsum_e2 : ∑ i : Ix, e i ^ 2 = (tr4 (revA (orbit V u))).re := by
      have hsq4 : (hrev_h.eigenvectorUnitary : Big)ᴴ *
          ((revA (orbit V u) * revA (orbit V u)) * (revA (orbit V u) * revA (orbit V u))) *
          (hrev_h.eigenvectorUnitary : Big) = diagonal (fun i => ((e i ^ 2 : ℝ) : ℂ)) := by
        have hx : (hrev_h.eigenvectorUnitary : Big)ᴴ *
            ((revA (orbit V u) * revA (orbit V u)) * (revA (orbit V u) * revA (orbit V u))) *
            (hrev_h.eigenvectorUnitary : Big) =
            ((hrev_h.eigenvectorUnitary : Big)ᴴ * (revA (orbit V u) * revA (orbit V u)) *
            (hrev_h.eigenvectorUnitary : Big)) *
            ((hrev_h.eigenvectorUnitary : Big)ᴴ * (revA (orbit V u) * revA (orbit V u)) *
            (hrev_h.eigenvectorUnitary : Big)) := by
          calc _ = (hrev_h.eigenvectorUnitary : Big)ᴴ *
                ((revA (orbit V u) * revA (orbit V u)) * ((hrev_h.eigenvectorUnitary : Big) *
                  (hrev_h.eigenvectorUnitary : Big)ᴴ) * (revA (orbit V u) * revA (orbit V u))) *
                (hrev_h.eigenvectorUnitary : Big) := by rw [hU2, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hx, hsq2, diagonal_mul_diagonal]
        ext a b; simp [diagonal_apply, sq]
      have ht := congrArg (fun M : Big => M.trace.re) hsq4
      rw [trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum] at ht
      simp only [Complex.ofReal_re] at ht
      simpa [tr4, Matrix.mul_assoc] using ht.symm
    have hcap := lem_cap he0 her (by rw [hsum_e]; linarith)
    rw [hsum_e, hsum_e2] at hcap
    dsimp only at htarget
    linarith
  · -- Case 2: `10/13 < μmax`, so `μmax` is the spectral radius (`> 1/2`).
    push Not at hμ_small
    have hμ_pos : 0 < μmax := by linarith
    -- Prove `μmax < 1` from `μmax^2 ≤ ∑ d_i^2 = squareSum u < 1`.
    have hU2 : (hrev_h.eigenvectorUnitary : Big) * (hrev_h.eigenvectorUnitary : Big)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using hrev_h.eigenvectorUnitary.property.2
    have hsum_d2 : ∑ i : Ix, d i ^ 2 = squareSum u := by
      have hraw := hrev_h.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
      have htr2 : (revA (orbit V u) * revA (orbit V u)).trace.re = squareSum u := by
        change (tr2 (revA (orbit V u))).re = squareSum u
        rw [tr2_revA_eq, orbit_tr2 hw.1]
      have hsqM : (hrev_h.eigenvectorUnitary : Big)ᴴ *
          (revA (orbit V u) * revA (orbit V u)) * (hrev_h.eigenvectorUnitary : Big) =
          diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) := by
        have hx : (hrev_h.eigenvectorUnitary : Big)ᴴ *
            (revA (orbit V u) * revA (orbit V u)) * (hrev_h.eigenvectorUnitary : Big) =
            ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
            (hrev_h.eigenvectorUnitary : Big)) *
            ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
            (hrev_h.eigenvectorUnitary : Big)) := by
          calc _ = (hrev_h.eigenvectorUnitary : Big)ᴴ *
                (revA (orbit V u) * ((hrev_h.eigenvectorUnitary : Big) *
                  (hrev_h.eigenvectorUnitary : Big)ᴴ) * revA (orbit V u)) *
                (hrev_h.eigenvectorUnitary : Big) := by
                rw [hU2, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hx, hraw, diagonal_mul_diagonal]
        ext a b; simp [diagonal_apply, sq, d]
      have ht := congrArg (fun M : Big => M.trace.re) hsqM
      rw [trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum] at ht
      simp only [Complex.ofReal_re] at ht
      exact ht.symm.trans htr2
    have hμ_lt_one : μmax < 1 := by
      have hle : μmax ^ 2 ≤ ∑ i : Ix, d i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ i0)
      nlinarith
    have hbound (i : Ix) : |d i| ≤ μmax := by
      rw [abs_le]
      exact ⟨by linarith [hd_lo i], hi0_max i (Finset.mem_univ i)⟩
    -- Take the unit eigenvector `ψ` of `revA (orbit V u)` at eigenvalue `μmax`.
    let ψ : Ix → ℂ := (hrev_h.eigenvectorUnitary : Big).col i0
    have hψ_unit : star ψ ⬝ᵥ ψ = 1 := by
      have hU1 := hrev_h.eigenvectorUnitary.property.1
      have := congrArg (fun M : Big => M i0 i0) hU1
      simpa [ψ, Matrix.mul_apply, conjTranspose_apply, col_apply, dotProduct, one_apply] using this
    have hψ_eig : revA (orbit V u) *ᵥ ψ = (μmax : ℂ) • ψ := by
      have hraw := hrev_h.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
      have hmul : revA (orbit V u) * (hrev_h.eigenvectorUnitary : Big) =
          (hrev_h.eigenvectorUnitary : Big) * diagonal (fun i => (d i : ℂ)) := by
        calc revA (orbit V u) * (hrev_h.eigenvectorUnitary : Big)
            = ((hrev_h.eigenvectorUnitary : Big) * (hrev_h.eigenvectorUnitary : Big)ᴴ) *
                revA (orbit V u) * (hrev_h.eigenvectorUnitary : Big) := by rw [hU2, Matrix.one_mul]
          _ = (hrev_h.eigenvectorUnitary : Big) *
                ((hrev_h.eigenvectorUnitary : Big)ᴴ * revA (orbit V u) *
                  (hrev_h.eigenvectorUnitary : Big)) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hraw]; rfl
      ext p
      have hc := congrArg (fun M : Big => M p i0) hmul
      simpa [ψ, mulVec, dotProduct, Matrix.mul_apply, col_apply, diagonal_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm, μmax] using hc
    -- Schmidt decomposition of `ψ`
    obtain ⟨a, b, s, ha_iso, hb_iso, hs_anti, hs_nn, hs_sum, hψ_schmidt⟩ :=
      Schmidt.decomposition ψ hψ_unit
    set p := s 0 ^ 2
    have hp_ge82 : 0.82 ≤ p := hproj μmax ψ hμ_small hψ_unit hψ_eig a b s ha_iso hb_iso
      hs_anti hs_nn hs_sum hψ_schmidt
    have hp_pos : 0 < p := by linarith
    have hp_le1 : p ≤ 1 := by
      have : s 0 ^ 2 ≤ ∑ i : Tri, s i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (s i)) (Finset.mem_univ 0)
      linarith
    -- Also show `zProduct μmax p ≤ u 8` via local unitary change to Schmidt basis + `conditional_leading_product`.
    have hprod_le : zProduct μmax p ≤ u 8 := by
      -- Build local unitaries `UA, UB` with columns `a, b`.
      let UA : Small := Matrix.of fun r c => a c r
      let UB : Small := Matrix.of fun r c => b c r
      have hUA1 : UAᴴ * UA = 1 := by
        ext i j; simpa [UA, Matrix.mul_apply, conjTranspose_apply, of_apply,
          Schmidt.iso, ip, dotProduct, one_apply] using ha_iso i j
      have hUB1 : UBᴴ * UB = 1 := by
        ext i j; simpa [UB, Matrix.mul_apply, conjTranspose_apply, of_apply,
          Schmidt.iso, ip, dotProduct, one_apply] using hb_iso i j
      have hUA2 : UA * UAᴴ = 1 := mul_eq_one_comm.mp hUA1
      have hUB2 : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUB1
      -- Local unitary `U := UA ⊗ₖ UB` maps `schmidtVec s` to `ψ` and preserves block-positivity & spectrum!
      let U : Big := UA ⊗ₖ UB
      have hU1 : Uᴴ * U = 1 := by
        ext ⟨i, j⟩ ⟨k, l⟩
        have h1 : (UAᴴ * UA) i k = (1 : Small) i k := congrArg (fun M : Small => M i k) hUA1
        have h2 : (UBᴴ * UB) j l = (1 : Small) j l := congrArg (fun M : Small => M j l) hUB1
        simp only [U, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
          Fintype.sum_prod_type, star_mul']
        have hfact : ∑ x : Tri, ∑ y : Tri,
            star (UA x i) * star (UB y j) * (UA x k * UB y l) =
            (∑ x : Tri, star (UA x i) * UA x k) * (∑ y : Tri, star (UB y j) * UB y l) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hfact]
        simp only [Matrix.mul_apply, conjTranspose_apply, one_apply] at h1 h2
        rw [h1, h2, one_apply]
        by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
      have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
      -- Bound any product expectation of `revA (orbit V u)` by `u 8`.
      have hrev_prod_le (x1 y1 : LocalVec) (hx1 : star x1 ⬝ᵥ x1 = 1) (hy1 : star y1 ⬝ᵥ y1 = 1) :
          (star (ket x1 y1) ⬝ᵥ (revA (orbit V u) *ᵥ ket x1 y1)).re ≤ u 8 := by
        -- `⟨x1 ⊗ y1, revA(W) (x1 ⊗ y1)⟩ = ⟨x1* ⊗ y1, W (x1* ⊗ y1)⟩`
        have hswap : star (ket x1 y1) ⬝ᵥ (revA (orbit V u) *ᵥ ket x1 y1) =
            star (ket (star x1) y1) ⬝ᵥ (orbit V u *ᵥ ket (star x1) y1) := by
          simp only [dotProduct, mulVec, revA, of_apply, ket, Pi.star_apply,
            Complex.star_def, map_mul, starRingEnd_self_apply, Fintype.sum_prod_type,
            Finset.mul_sum]
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k
            rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
        rw [hswap]
        let v := ket (star x1) y1
        have hv1 : star v ⬝ᵥ v = 1 := by
          have : star v ⬝ᵥ v = (star (star x1) ⬝ᵥ star x1) * (star y1 ⬝ᵥ y1) := by
            simp only [v, ket, dotProduct, Pi.star_apply, star_mul', star_star, Fintype.sum_prod_type]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hst : star (star x1) ⬝ᵥ star x1 = 1 := by
            have := congrArg star hx1
            simpa [dotProduct, star_sum, star_mul', mul_comm] using this
          rw [this, hst, hy1, mul_one]
        -- `⟨v, orbit V u v⟩ = ∑ k, u k * |((Vᴴ *ᵥ v) k)|^2 ≤ u 8 * ∑ |...| = u 8`
        let c := Vᴴ *ᵥ v
        have hc_sum : ∑ k : Fin 9, Complex.normSq (c k) = 1 := by
          have hdot : star c ⬝ᵥ c = 1 := by
            calc star c ⬝ᵥ c = star v ⬝ᵥ (V *ᵥ (Vᴴ *ᵥ v)) := by
                  simp only [c, star_mulVec, dotProduct_mulVec, conjTranspose_conjTranspose]
              _ = star v ⬝ᵥ v := by rw [mulVec_mulVec, hw.1.2, one_mulVec]
              _ = 1 := hv1
          have hre := congrArg Complex.re hdot
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re,
            ← Complex.normSq_eq_norm_sq] at hre
          exact hre
        have hval : (star v ⬝ᵥ (orbit V u *ᵥ v)).re = ∑ k : Fin 9, u k * Complex.normSq (c k) := by
          have h1 : star v ⬝ᵥ (orbit V u *ᵥ v) = star c ⬝ᵥ (diagonal (fun k => (u k : ℂ)) *ᵥ c) := by
            simp only [orbit, c, Matrix.mul_assoc, ← mulVec_mulVec, ← dotProduct_mulVec,
              star_mulVec, conjTranspose_conjTranspose]
          rw [h1]
          simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.star_def,
            Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show conj (c k) * ((u k : ℂ) * c k) = ((u k : ℝ) : ℂ) * (conj (c k) * c k) by ring,
            Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        rw [hval]
        calc ∑ k : Fin 9, u k * Complex.normSq (c k)
            ≤ ∑ k : Fin 9, u 8 * Complex.normSq (c k) :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_right (hw.2.1 (Fin.le_last k)) (Complex.normSq_nonneg _)
          _ = u 8 := by rw [← Finset.mul_sum, hc_sum, mul_one]
      -- Case `p = 1`: `ψ = productVec (a 0) (b 0)`, immediate!
      by_cases hp1 : p = 1
      · have hs0 : s 0 = 1 := by
          have : s 0 ^ 2 = 1 := hp1
          nlinarith [hs_nn 0]
        have hs1 : s 1 = 0 := by
          rw [Fin.sum_univ_three] at hs_sum; nlinarith [hs_nn 1, hs_nn 2]
        have hs2 : s 2 = 0 := by
          rw [Fin.sum_univ_three] at hs_sum; nlinarith [hs_nn 1, hs_nn 2]
        have hψ_prod : ψ = ket (a 0) (b 0) := by
          rw [hψ_schmidt, Fin.sum_univ_three, hs0, hs1, hs2]
          ext ⟨r, c⟩; simp [productVec, ket]
        have ha0 : star (a 0) ⬝ᵥ a 0 = 1 := by simpa [ip] using ha_iso 0 0
        have hb0 : star (b 0) ⬝ᵥ b 0 = 1 := by simpa [ip] using hb_iso 0 0
        have hle := hrev_prod_le (a 0) (b 0) ha0 hb0
        have hval : (star (ket (a 0) (b 0)) ⬝ᵥ (revA (orbit V u) *ᵥ ket (a 0) (b 0))).re = μmax := by
          rw [← hψ_prod, hψ_eig, dotProduct_smul, hψ_unit, smul_eq_mul, mul_one, Complex.ofReal_re]
        have hzp : zProduct μmax 1 = μmax := by unfold zProduct; ring
        rw [hp1, hzp]; linarith
      · -- Case `p < 1`: use `SixKernel.conditional_leading_product`!
        have hp_lt1 : p < 1 := lt_of_le_of_ne hp_le1 hp1
        set q := 1 - p
        have hq_pos : 0 < q := by linarith
        set β := s 1 / Real.sqrt q
        set γ := s 2 / Real.sqrt q
        have hβ_nn : 0 ≤ β := div_nonneg (hs_nn 1) (Real.sqrt_nonneg _)
        have hγ_nn : 0 ≤ γ := div_nonneg (hs_nn 2) (Real.sqrt_nonneg _)
        have hbg : β ^ 2 + γ ^ 2 = 1 := by
          have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq_pos.le
          rw [Fin.sum_univ_three] at hs_sum
          dsimp only [β, γ]; rw [div_pow, div_pow, hsqq, ← add_div]
          exact div_eq_one_iff_eq hq_pos.ne' |>.mpr (by linarith)
        let W' : Big := Uᴴ * revA (orbit V u) * U
        have hW'_h : W'.IsHermitian := by
          dsimp only [W']
          rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
            hrev_h.eq, Matrix.mul_assoc]
        let X : Ix → ℂ := fun (r, c) =>
          if r = 0 ∧ c = 0 then (Real.sqrt p : ℂ)
          else if r = 1 ∧ c = 1 then (Real.sqrt (1 - p) * β : ℂ)
          else if r = 2 ∧ c = 2 then (Real.sqrt (1 - p) * γ : ℂ)
          else 0
        have hUX : U *ᵥ X = ψ := by
          have hs0_eq : (Real.sqrt p : ℂ) = (s 0 : ℂ) := by rw [Real.sqrt_sq (hs_nn 0)]
          have hs1_eq : (Real.sqrt (1 - p) * β : ℂ) = (s 1 : ℂ) := by
            dsimp only [β]; exact_mod_cast mul_div_cancel₀ (s 1) (Real.sqrt_pos.mpr hq_pos).ne'
          have hs2_eq : (Real.sqrt (1 - p) * γ : ℂ) = (s 2 : ℂ) := by
            dsimp only [γ]; exact_mod_cast mul_div_cancel₀ (s 2) (Real.sqrt_pos.mpr hq_pos).ne'
          rw [hψ_schmidt]
          ext ⟨r, c⟩
          simp only [U, X, mulVec, dotProduct, kroneckerMap_apply, UA, UB, of_apply,
            Fintype.sum_prod_type, Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply,
            productVec, Complex.real_smul, Fin.isValue, Fin.reduceEq, and_self, and_false,
            false_and, ↓reduceIte, mul_zero, add_zero, zero_add, hs0_eq, hs1_eq, hs2_eq]
          ring
        have hW'_eig : W' *ᵥ X = (μmax : ℂ) • X := by
          dsimp only [W']
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hUX, hψ_eig, mulVec_smul]
          congr 1
          rw [← hUX, mulVec_mulVec, hU1, one_mulVec]
        have hX_unit : star X ⬝ᵥ X = 1 := by
          calc star X ⬝ᵥ X = star (U *ᵥ X) ⬝ᵥ (U *ᵥ X) := by
                rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU1, vecMul_one]
            _ = star ψ ⬝ᵥ ψ := by rw [hUX]
            _ = 1 := hψ_unit
        have hW'_tr : W'.trace = 1 := by
          dsimp only [W']
          rw [trace_mul_cycle, hU2, Matrix.one_mul, revA_trace_eq, orbit_trace hw.1, hw.2.2.1,
            Complex.ofReal_one]
        -- Define normalized conditional form `C := (1 - μmax)⁻¹ • (W' - μmax • outer X)`
        have h1m_pos : 0 < 1 - μmax := by linarith
        let C : Big := (1 - μmax)⁻¹ • (W' - μmax • outer X)
        have hC_cond : Conditional X C := by
          have hC0 : Conditional X (W' - μmax • outer X) := by
            have hW'_bp : BlockPositive W' := by
              have hpt := ptB_blockPositive_iff.mpr (orbit_positive hw.2.2.2)
              have hrev_bp : BlockPositive (revA (orbit V u)) := by
                have heq : revA (orbit V u) = (ptB (orbit V u))ᵀ := by
                  rw [ptB_eq_revA_transpose, transpose_transpose]
                rw [heq]; refine ⟨hrev_h, fun x1 y1 => ?_⟩
                have h := hpt.2 (star x1) (star y1)
                have hket : ket (star x1) (star y1) = star (ket x1 y1) := by ext ⟨p, q⟩; simp [ket]
                have hq : star (ket x1 y1) ⬝ᵥ ((ptB (orbit V u))ᵀ *ᵥ ket x1 y1) =
                    star (ket (star x1) (star y1)) ⬝ᵥ (ptB (orbit V u) *ᵥ ket (star x1) (star y1)) := by
                  rw [hket, star_star, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
                rw [hq]; exact h
              refine ⟨hW'_h, fun x1 y1 => ?_⟩
              have hU_ket : U *ᵥ ket x1 y1 = ket (UA *ᵥ x1) (UB *ᵥ y1) := by
                ext ⟨r, c⟩
                simp only [U, ket, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
              have hev : star (ket x1 y1) ⬝ᵥ (W' *ᵥ ket x1 y1) =
                  star (U *ᵥ ket x1 y1) ⬝ᵥ (revA (orbit V u) *ᵥ (U *ᵥ ket x1 y1)) := by
                simp only [W', Matrix.mul_assoc, ← mulVec_mulVec, ← dotProduct_mulVec,
                  star_mulVec]
              rw [hev, hU_ket]; exact hrev_bp.2 _ _
            exact conditional_of_top_eig hW'_bp hW'_eig hX_unit
          refine ⟨hC0.1.smul (by rfl), ?_, fun x1 y1 hperp => ?_⟩
          · dsimp only [C]; rw [smul_mulVec, hC0.2.1, smul_zero]
          · dsimp only [C]
            rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact mul_nonneg (inv_nonneg.mpr h1m_pos.le) (hC0.2.2 x1 y1 hperp)
        have hC_tr : C.trace.re = 1 := by
          have hout_tr : (outer X).trace = 1 := by
            have : (outer X).trace = star X ⬝ᵥ X := by
              simp [outer, Matrix.trace, diag_apply, vecMulVec_apply, dotProduct, mul_comm]
            rw [this, hX_unit]
          dsimp only [C]
          rw [trace_smul, trace_sub, trace_smul, hW'_tr, hout_tr, Complex.real_smul,
            Complex.real_smul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            ← Complex.ofReal_mul, inv_mul_cancel₀ h1m_pos.ne', Complex.ofReal_one, Complex.one_re]
        have hcond := conditional_leading_product hp_pos hp_lt1 hβ_nn hγ_nn hbg hC_cond hC_tr
        dsimp only at hcond
        -- Express `e₀₀ = √p • X + √(1-p) • ξ` and evaluate `⟨e₀₀, W' e₀₀⟩`.
        let ξ : Ix → ℂ := fun (r, c) =>
          if r = 0 ∧ c = 0 then (Real.sqrt (1 - p) : ℂ)
          else if r = 1 ∧ c = 1 then -(Real.sqrt p * β : ℂ)
          else if r = 2 ∧ c = 2 then -(Real.sqrt p * γ : ℂ)
          else 0
        have he00 : ket (Pi.single 0 1) (Pi.single 0 1) =
            (Real.sqrt p : ℂ) • X + (Real.sqrt (1 - p) : ℂ) • ξ := by
          have hsp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le]
          have hsq' : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq_pos.le]
          ext ⟨r, c⟩
          fin_cases r <;> fin_cases c <;>
            simp [ket, X, ξ]
          · rw [hsp, hsq', ← Complex.ofReal_add]; norm_num
          · ring
          · ring
        have hXξ : star X ⬝ᵥ ξ = 0 := by
          simp only [X, ξ, dotProduct, Pi.star_apply, Complex.star_def, Fintype.sum_prod_type,
            Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
            ↓reduceIte, map_zero, zero_mul, add_zero, zero_add, Complex.conj_ofReal, map_mul]
          have hbgC : (β : ℂ) * β + (γ : ℂ) * γ = 1 := by
            have := congrArg (fun r : ℝ => (r : ℂ)) hbg
            simpa [sq] using this
          linear_combination -(Real.sqrt p : ℂ) * (Real.sqrt (1 - p) : ℂ) * hbgC
        have hξX : star ξ ⬝ᵥ X = 0 := by
          have hst : star (star X ⬝ᵥ ξ) = 0 := by rw [hXξ, star_zero]
          rw [← hst]
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        have hW'_decomp : W' = (μmax : ℝ) • outer X + (1 - μmax) • C := by
          dsimp only [C]
          rw [smul_smul, mul_inv_cancel₀ h1m_pos.ne', one_smul, add_sub_cancel]
        have hCX : C *ᵥ X = 0 := hC_cond.2.1
        have hXC : star X ⬝ᵥ (C *ᵥ ξ) = 0 := by
          calc star X ⬝ᵥ (C *ᵥ ξ) = star (C *ᵥ X) ⬝ᵥ ξ := by
                rw [star_mulVec, dotProduct_mulVec, hC_cond.1.eq]
            _ = 0 := by simp [hCX]
        have hout_mul (v : Ix → ℂ) : outer X *ᵥ v = (star X ⬝ᵥ v) • X := by
          ext r; simp [outer, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
        have heval_e00 :
            (star (ket (Pi.single 0 1) (Pi.single 0 1)) ⬝ᵥ
              (W' *ᵥ ket (Pi.single 0 1) (Pi.single 0 1))).re =
            μmax * p + (1 - μmax) * (1 - p) * (star ξ ⬝ᵥ (C *ᵥ ξ)).re := by
          rw [he00, hW'_decomp, add_mulVec, smul_mulVec, smul_mulVec, mulVec_add, mulVec_add,
            mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, hout_mul, hout_mul,
            hX_unit, hXξ, hCX]
          simp only [smul_zero, zero_smul, one_smul, add_zero, zero_add]
          simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
            dotProduct_smul, hX_unit, hξX, hXC, mul_zero, add_zero, zero_add,
            smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
          have hsp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le]
          have hsq' : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq_pos.le]
          simp only [mul_one, ← mul_assoc, hsp, hsq', Complex.real_smul, Complex.add_re,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        have hW'_e00_le :
            (star (ket (Pi.single 0 1) (Pi.single 0 1)) ⬝ᵥ
              (W' *ᵥ ket (Pi.single 0 1) (Pi.single 0 1))).re ≤ u 8 := by
          have hU_e00 : U *ᵥ ket (Pi.single 0 1) (Pi.single 0 1) = ket (a 0) (b 0) := by
            ext ⟨r, c⟩
            simp [U, UA, UB, ket, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
              Pi.single_apply]
          have hev : star (ket (Pi.single 0 1) (Pi.single 0 1)) ⬝ᵥ
              (W' *ᵥ ket (Pi.single 0 1) (Pi.single 0 1)) =
              star (ket (a 0) (b 0)) ⬝ᵥ (revA (orbit V u) *ᵥ ket (a 0) (b 0)) := by
            rw [← hU_e00]
            simp only [W', Matrix.mul_assoc, ← mulVec_mulVec, ← dotProduct_mulVec,
              star_mulVec, conjTranspose_conjTranspose]
          rw [hev]
          exact hrev_prod_le (a 0) (b 0) (by simpa [ip] using ha_iso 0 0)
            (by simpa [ip] using hb_iso 0 0)
        unfold zProduct
        have hcoef_nn : 0 ≤ (1 - μmax) * (1 - p) := mul_nonneg h1m_pos.le hq_pos.le
        have hmul_le := mul_le_mul_of_nonneg_left hcond hcoef_nn
        have hsimp : (1 - μmax) * (1 - p) * (-hParam p / (1 - hParam p)) =
            -((1 - μmax) * (1 - p) * hParam p / (1 - hParam p)) := by ring
        linarith
    exact lem_six_target_from_eig hw hM htarget hμ_pos hμ_lt_one.le hp_le1 hbound
      (fun _ => hp_ge82) hprod_le

/-! ### 4. Main theorem `thm:first`: no contact pair has `x 6 = x 7 = x 8` -/

/-- Helper: finite-enumeration membership in `FirstSix.Cert.profiles`. -/
private theorem mem_profiles_S {G : List Nat}
    (hsub : G.Sublist [1, 2, 3, 4, 5, 6]) (hne : G ≠ []) (hlen : G.length ≤ 3)
    (h2 : G ≠ [2]) (h12 : G ≠ [1, 2]) (h5 : G ≠ [5]) :
    (false, G) ∈ FirstSix.Cert.profiles := by
  have hall : ∀ L ∈ ([1, 2, 3, 4, 5, 6] : List Nat).sublists,
      L ≠ [] → L.length ≤ 3 → L ≠ [2] → L ≠ [1, 2] → L ≠ [5] →
      (false, L) ∈ FirstSix.Cert.profiles := by
    decide
  exact hall G (List.mem_sublists.mpr hsub) hne hlen h2 h12 h5

private theorem mem_profiles_D {G : List Nat}
    (hsub : G.Sublist [1, 2, 3, 4, 5, 6]) (h6 : 6 ∈ G) (hlen : G.length ≤ 5) :
    (true, G) ∈ FirstSix.Cert.profiles := by
  have hall : ∀ L ∈ ([1, 2, 3, 4, 5, 6] : List Nat).sublists,
      6 ∈ L → L.length ≤ 5 → (true, L) ∈ FirstSix.Cert.profiles := by
    decide
  exact hall G (List.mem_sublists.mpr hsub) h6 hlen

set_option maxHeartbeats 800000 in
/-- `a22886` Theorem `thm:first` ("Three equal last eigenvalues / Gaps among the first six positions"):
no `Joint.ContactPair V u x` satisfying `SixProjectionHyp V u x` can have `x 6 = x 7 ∧ x 7 = x 8`. -/
theorem thm_first {V : Frame} {u x : Spec} (hc : Joint.ContactPair V u x)
    (h67 : x 6 = x 7) (h78 : x 7 = x 8)
    (hproj : SixProjectionHyp V u x) : False := by
  obtain ⟨hw, _, _, hsq, hx_sec, hres, _, hcert, hbal, _⟩ := hc
  have hx_feas : Feasible x := hx_sec.1
  have hx8_pos : 0 < x 8 := hres.2.2.2.1
  have hx70 : x 7 < x 0 := hres.2.2.2.2.1
  -- Scale `lam := (x 8)⁻¹ • x` so `lam 6 = lam 7 = lam 8 = 1`.
  let inv8 : ℝ := (x 8)⁻¹
  have hinv8_pos : 0 < inv8 := inv_pos.mpr hx8_pos
  let lam : Spec := inv8 • x
  have hlam_feas : Feasible lam := hx_feas.scale hinv8_pos.le
  have hlam8 : lam 8 = 1 := inv_mul_cancel₀ hx8_pos.ne'
  have hlam7 : lam 7 = 1 := by simp [lam, h78, inv8, inv_mul_cancel₀ hx8_pos.ne']
  have hlam6 : lam 6 = 1 := by simp [lam, h67, h78, inv8, inv_mul_cancel₀ hx8_pos.ne']
  have hscaled : scaledSpec lam := ⟨hlam_feas, hlam6, hlam7, hlam8⟩
  have hlam70 : lam 7 < lam 0 := by
    change inv8 * x 7 < inv8 * x 0
    exact mul_lt_mul_of_pos_left hx70 hinv8_pos
  -- Build gap list `G ⊆ [1, 2, 3, 4, 5, 6]`.
  let hasGap (k : Nat) : Bool :=
    if h : k - 1 < 8 then decide (0 < gap x ⟨k - 1, h⟩) else false
  let G : List Nat := [1, 2, 3, 4, 5, 6].filter hasGap
  have hG_sub : G.Sublist [1, 2, 3, 4, 5, 6] := List.filter_sublist
  have hG_mem (k : Nat) : k ∈ G ↔ k ∈ ([1, 2, 3, 4, 5, 6] : List Nat) ∧
      ∃ h : k - 1 < 8, 0 < gap x ⟨k - 1, h⟩ := by
    simp only [G, List.mem_filter, hasGap]
    constructor
    · rintro ⟨hm, hb⟩
      split_ifs at hb with h
      exact ⟨hm, h, of_decide_eq_true hb⟩
    · rintro ⟨hm, h, hg⟩
      exact ⟨hm, by simp [h, hg]⟩
  have hG_ok : ∀ k ∈ G, 1 ≤ k ∧ k ≤ 6 := by
    intro k hk
    have hm := (hG_mem k).mp hk |>.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hgap_scale (j : Fin 8) : gap lam j = inv8 * gap x j := by
    simp only [gap, lam, Pi.smul_apply, smul_eq_mul]; ring
  have hG_zero (j : Fin 8) (hn : (j.val + 1) ∉ G) : gap x j = 0 := by
    have hnn := gap_nn hx_feas j
    by_contra hne
    have hpos : 0 < gap x j := lt_of_le_of_ne hnn (Ne.symm hne)
    fin_cases j
    all_goals first
      | (apply hn; exact (hG_mem _).mpr ⟨by decide, by omega, hpos⟩)
      | (change x 6 - x 7 > 0 at hpos; linarith)
      | (change x 7 - x 8 > 0 at hpos; linarith)
  have hG_zero_lam (j : Fin 8) (hn : (j.val + 1) ∉ G) : gap lam j = 0 := by
    rw [hgap_scale, hG_zero j hn, mul_zero]
  have hG_pos_lam (k : Nat) (hk : k ∈ G) (h : k - 1 < 8) : 0 < gap lam ⟨k - 1, h⟩ := by
    obtain ⟨_, _, hg⟩ := (hG_mem k).mp hk
    rw [hgap_scale]; exact mul_pos hinv8_pos hg
  have hG_ne : G ≠ [] := by
    intro hemp
    have hall : ∀ j : Fin 8, gap x j = 0 := fun j => hG_zero j (by rw [hemp]; simp)
    have h06 : x 0 = x 6 := by
      have h0 : x 0 = x 1 := sub_eq_zero.mp (hall 0)
      have h1 : x 1 = x 2 := sub_eq_zero.mp (hall 1)
      have h2 : x 2 = x 3 := sub_eq_zero.mp (hall 2)
      have h3 : x 3 = x 4 := sub_eq_zero.mp (hall 3)
      have h4 : x 4 = x 5 := sub_eq_zero.mp (hall 4)
      have h5 : x 5 = x 6 := sub_eq_zero.mp (hall 5)
      linarith
    linarith
  -- Relate `G.length` to `ties x`: `G.length + ties x = 8`.
  have hties_len : G.length + ties x = 8 := by
    have hcard_g : G.length = (Finset.univ.filter fun j : Fin 8 => gap x j ≠ 0).card := by
      have hnodup : G.Nodup := hG_sub.nodup (by decide)
      rw [← List.toFinset_card_of_nodup hnodup]
      refine Finset.card_bij (fun k hk => ⟨k - 1, by
        have := hG_ok k (List.mem_toFinset.mp hk); omega⟩) ?_ ?_ ?_
      · intro k hk
        have hm := List.mem_toFinset.mp hk
        obtain ⟨_, h, hg⟩ := (hG_mem k).mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.ne'⟩
      · intro k1 hk1 k2 hk2 heq
        have h1 := hG_ok k1 (List.mem_toFinset.mp hk1)
        have h2 := hG_ok k2 (List.mem_toFinset.mp hk2)
        have hv : k1 - 1 = k2 - 1 := congrArg Fin.val heq
        omega
      · intro j hj
        have hne := (Finset.mem_filter.mp hj).2
        have hm : (j.val + 1) ∈ G := by
          by_contra hn; exact hne (hG_zero j hn)
        exact ⟨j.val + 1, List.mem_toFinset.mpr hm, Fin.ext (by simp)⟩
    have hties_eq : ties x = (Finset.univ.filter fun j : Fin 8 => gap x j = 0).card := by
      unfold ties Ties
      exact Fintype.card_subtype _
    rw [hcard_g, hties_eq]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 8))) (p := fun j : Fin 8 => gap x j = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hcompl
    linarith
  -- Unpack `NormalCertificate x u`: active kernels `p1, p2` and mixing weight `t ∈ [0, 1]`.
  obtain ⟨a, b, ha, hb, t, ht, hpref_x⟩ := hcert
  -- Helper: extract `(d, e, v, w)` from `NormalAt x r` with `0.66 < v^2 + w^2`.
  have extract_kernel {r : Row} (hr : NormalAt x r) :
      ∃ d e : Fin 9, ((d = 5 ∧ e = 6) ∨ (d = 6 ∧ e = 5)) ∧
      ∃ v w : ℝ, 0 ≤ w ∧ w ≤ v ∧ v ≤ 1 ∧
        H lam d e *ᵥ ![1, v, w] = 0 ∧
        0.66 < v ^ 2 + w ^ 2 ∧
        r = normal d e ![1, v, w] ∧
        (d = 5 ∧ e = 6 → 1 ≤ v * (v + w) ∧ (lam 6 < lam 5 → w ≤ v ^ 2)) ∧
        (d = 6 ∧ e = 5 → (lam 6 < lam 5 → v ^ 2 ≤ w) ∧ (lam 5 = lam 6 → 1 ≤ v * (v + w))) := by
    have hker_scale {d e : Fin 9} {p : Qutrit.V} (hk : H x d e *ᵥ p = 0) :
        H lam d e *ᵥ p = 0 := by
      change H (inv8 • x) d e *ᵥ p = 0
      rw [H_scale, smul_mulVec, hk, smul_zero]
    rcases hr with ⟨p, hp, hp0, rfl⟩ | ⟨p, hp, hp0, rfl⟩
    · have hkl := hker_scale hp
      have hord := kernel_ordered hlam_feas hlam70 (Or.inl ⟨rfl, rfl⟩) hkl hp0
      have hp_eq : p = ![1, p 1, p 2] := by
        funext i; fin_cases i <;> simp [hp0]
      rw [hp_eq] at hkl ⊢
      have hact : Active7 lam (p 1) (p 2) := ⟨hscaled, hord.1, hord.2.1, hord.2.2, hkl⟩
      have h66 := lem_six_kernel_7 hact
      have hvw1 : 1 ≤ p 1 * (p 1 + p 2) := by
        have hr0 := congrFun hkl 0; have hr1 := congrFun hkl 1
        simp [H, mulVec, dotProduct, Fin.sum_univ_three, hlam8, hlam7, hlam6] at hr0 hr1
        have hC : 0 ≤ lam 2 - lam 4 := by linarith [hlam_feas.1 (show (2 : Fin 9) ≤ 4 by decide)]
        have hBA : lam 1 - lam 5 ≤ lam 0 - 1 := by
          linarith [hlam_feas.1 (show (0 : Fin 9) ≤ 1 by decide),
            hlam_feas.1 (show (5 : Fin 9) ≤ 8 by decide), hlam8]
        have hA_le : lam 0 - 1 ≤ 2 * p 1 := by nlinarith only [hr1, hC, hord.1]
        have hv_nn : 0 ≤ p 1 := hord.1.trans hord.2.1
        nlinarith only [hr0, hA_le, hBA, hord.1, hv_nn]
      refine ⟨5, 6, Or.inl ⟨rfl, rfl⟩, p 1, p 2, hord.1, hord.2.1, hord.2.2, hkl, h66, rfl,
        fun _ => ⟨hvw1, fun hlt => kernel_parabola_7 hlam_feas hlt hkl⟩,
        fun h => by omega⟩
    · have hkl := hker_scale hp
      have hord := kernel_ordered hlam_feas hlam70 (Or.inr ⟨rfl, rfl⟩) hkl hp0
      have hp_eq : p = ![1, p 1, p 2] := by
        funext i; fin_cases i <;> simp [hp0]
      rw [hp_eq] at hkl ⊢
      have hact : Active6 lam (p 1) (p 2) := ⟨hscaled, hord.1, hord.2.1, hord.2.2, hkl⟩
      have h66 := lem_six_kernel_6 hact
      refine ⟨6, 5, Or.inr ⟨rfl, rfl⟩, p 1, p 2, hord.1, hord.2.1, hord.2.2, hkl, h66, rfl,
        fun h => by omega,
        fun _ => ⟨fun hlt => kernel_parabola_6 hlam_feas hlt hkl, fun heq => by
          have hM : H lam 6 5 = H lam 5 6 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [H, heq]
          rw [hM] at hkl
          have hr0 := congrFun hkl 0; have hr1 := congrFun hkl 1
          simp [H, mulVec, dotProduct, Fin.sum_univ_three, hlam8, hlam7, hlam6] at hr0 hr1
          have hC : 0 ≤ lam 2 - lam 4 := by linarith [hlam_feas.1 (show (2 : Fin 9) ≤ 4 by decide)]
          have hBA : lam 1 - lam 5 ≤ lam 0 - 1 := by
            linarith [hlam_feas.1 (show (0 : Fin 9) ≤ 1 by decide),
              hlam_feas.1 (show (5 : Fin 9) ≤ 8 by decide), hlam8]
          have hA_le : lam 0 - 1 ≤ 2 * p 1 := by nlinarith only [hr1, hC, hord.1]
          have hv_nn : 0 ≤ p 1 := hord.1.trans hord.2.1
          nlinarith only [hr0, hA_le, hBA, hord.1, hv_nn]⟩⟩
  obtain ⟨d1, e1, hde1, v1, w1, hw1_0, hw1_v, hv1_1, hker1, h66_1, ha_eq, h1_7, h1_6⟩ :=
    extract_kernel ha
  obtain ⟨d2, e2, hde2, v2, w2, hw2_0, hw2_v, hv2_1, hker2, h66_2, hb_eq, h2_7, h2_6⟩ :=
    extract_kernel hb
  -- Bound `u 8 < 0.603` from `hpref_x` at `headVec 7` + `lem_six_kernel_M`!
  have hu8_le_mix : u 8 ≤ (1 - t) * (1 / (1 + v1 ^ 2 + w1 ^ 2)) +
      t * (1 / (1 + v2 ^ 2 + w2 ^ 2)) := by
    have h7 := (hpref_x.2 7).1
    rw [margin_value, ha_eq, hb_eq] at h7
    have hpu : price (headVec 7) u = 1 - u 8 := by
      have htot := hw.2.2.1
      unfold total at htot
      unfold price headVec
      rw [Fin.sum_univ_castSucc] at htot ⊢
      have hcast : ∀ i : Fin 8, (if i.castSucc.val ≤ (7 : Fin 8).val then (1 : ℝ) else 0) * u i.castSucc =
          u i.castSucc := fun i => by simp [show i.val ≤ 7 by omega]
      simp only [hcast]
      have hlast : (if (Fin.last 8).val ≤ (7 : Fin 8).val then (1 : ℝ) else 0) * u (Fin.last 8) = 0 := by
        simp
      rw [hlast, add_zero]
      change ∑ i : Fin 8, u i.castSucc = 1 - u (Fin.last 8)
      linarith only [htot]
    have hn1 : normal d1 e1 ![1, v1, w1] (headVec 7) = 1 - 1 / (1 + v1 ^ 2 + w1 ^ 2) := by
      have hden : (0 : ℝ) < 1 + v1 ^ 2 + w1 ^ 2 := by positivity
      have hne : -normal d1 e1 ![1, v1, w1] (headVec 7) = prefixF v1 w1 7 := by
        rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using neg_normal_56_headVec v1 w1 7
        · simpa using neg_normal_65_headVec v1 w1 7
      simp only [prefixF] at hne
      have hneg : (-w1 ^ 2 - v1 ^ 2) / (1 + v1 ^ 2 + w1 ^ 2) =
          -((w1 ^ 2 + v1 ^ 2) / (1 + v1 ^ 2 + w1 ^ 2)) := by ring
      have : normal d1 e1 ![1, v1, w1] (headVec 7) = (w1 ^ 2 + v1 ^ 2) / (1 + v1 ^ 2 + w1 ^ 2) := by
        linarith only [hne, hneg]
      rw [this]; field_simp [hden.ne']; ring
    have hn2 : normal d2 e2 ![1, v2, w2] (headVec 7) = 1 - 1 / (1 + v2 ^ 2 + w2 ^ 2) := by
      have hden : (0 : ℝ) < 1 + v2 ^ 2 + w2 ^ 2 := by positivity
      have hne : -normal d2 e2 ![1, v2, w2] (headVec 7) = prefixF v2 w2 7 := by
        rcases hde2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using neg_normal_56_headVec v2 w2 7
        · simpa using neg_normal_65_headVec v2 w2 7
      simp only [prefixF] at hne
      have hneg : (-w2 ^ 2 - v2 ^ 2) / (1 + v2 ^ 2 + w2 ^ 2) =
          -((w2 ^ 2 + v2 ^ 2) / (1 + v2 ^ 2 + w2 ^ 2)) := by ring
      have : normal d2 e2 ![1, v2, w2] (headVec 7) = (w2 ^ 2 + v2 ^ 2) / (1 + v2 ^ 2 + w2 ^ 2) := by
        linarith only [hne, hneg]
      rw [this]; field_simp [hden.ne']; ring
    rw [hpu, hn1, hn2] at h7
    linarith only [h7]
  have hu8_lt : u 8 < 0.603 := by
    apply lem_six_kernel_M
    refine ⟨2, ![1 - t, t], ![v1, v2], ![w1, w2], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [sub_nonneg.mpr ht.2, ht.1]
    · simp [Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [h66_1, h66_2]
    · simpa [Fin.sum_univ_two] using hu8_le_mix
  -- Build `ContactVec u` (using `price_lower`, `NegativeIndex.fifth`, `ThreeLargest.three_largest_395`).
  have hu0_ge : -(1 / 2 : ℝ) ≤ u 0 := by
    have hlow := price_lower hw.1 hw.2.2.2 0
    rw [hw.2.2.1] at hlow; linarith
  have hu4_nn : 0 ≤ u 4 := Segre.fifth hw.1 hw.2.1 hw.2.2.2
  have h603_eq : (0.603 : ℝ) = 603 / 1000 := by norm_num
  have hcontact : ContactVec u :=
    { mono := hw.2.1
      sum_one := hw.2.2.1
      first_ge := by linarith only [hu0_ge]
      abs_le := fun i => abs_le.mpr
        ⟨by linarith only [hu0_ge, hw.2.1 (show (0 : Fin 9) ≤ i by omega)],
         by linarith only [hu8_lt, h603_eq, hw.2.1 (show i ≤ 8 by omega)]⟩
      fifth_nn := hu4_nn
      three_395 := fun h395 =>
        Three.three_largest_395 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 h395 }
  -- Helper: `neg_normal_eq_prefixF` for an active kernel of `lam` (regardless of `lam 5 = lam 6` or `<`).
  have kernel_prefix_eq {d e : Fin 9} {v w : ℝ}
      (hde : (d = 5 ∧ e = 6) ∨ (d = 6 ∧ e = 5))
      (hker : H lam d e *ᵥ ![1, v, w] = 0)
      (hp7 : d = 5 ∧ e = 6 → lam 6 < lam 5 → w ≤ v ^ 2)
      (hp6 : d = 6 ∧ e = 5 → lam 6 < lam 5 → v ^ 2 ≤ w) (k : Fin 8) :
      (k.val ≠ 5 ∨ lam 6 < lam 5) → -normal d e ![1, v, w] (headVec k) = prefixF v w k.val := by
    intro hcond
    rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hcond with hne | hlt
      · rw [neg_normal_56_headVec, if_neg hne]
      · exact neg_normal_56_eq_prefixF (hp7 ⟨rfl, rfl⟩ hlt) k
    · rcases hcond with hne | hlt
      · rw [neg_normal_65_headVec, if_neg hne]
      · exact neg_normal_65_eq_prefixF (hp6 ⟨rfl, rfl⟩ hlt) k
  -- Helper: `-normal d e ![1, v, w] (headVec k) ≤ prefixF v w k.val` ALWAYS holds!
  have kernel_prefix_le {d e : Fin 9} {v w : ℝ}
      (hde : (d = 5 ∧ e = 6) ∨ (d = 6 ∧ e = 5)) (k : Fin 8) :
      -normal d e ![1, v, w] (headVec k) ≤ prefixF v w k.val := by
    rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [neg_normal_56_headVec]
      split_ifs with h5
      · rw [h5]; unfold prefixF; exact le_max_left _ _
      · exact le_rfl
    · rw [neg_normal_65_headVec]
      split_ifs with h5
      · rw [h5]; unfold prefixF; exact le_max_right _ _
      · exact le_rfl
  have hnd1 : NoDom G v1 w1 :=
    noDom_of_active hlam_feas hG_ne (fun k hk => ⟨(hG_ok k hk).1, by linarith [(hG_ok k hk).2]⟩)
      hG_zero_lam hG_pos_lam hker1 (kernel_prefix_le hde1)
  have hnd2 : NoDom G v2 w2 :=
    noDom_of_active hlam_feas hG_ne (fun k hk => ⟨(hG_ok k hk).1, by linarith [(hG_ok k hk).2]⟩)
      hG_zero_lam hG_pos_lam hker2 (kernel_prefix_le hde2)
  -- Complementarity at every `k ∈ G`: `negPref u k = (1-t)*(-a(headVec(k-1))) + t*(-b(headVec(k-1)))`.
  have hgap_eq (k : Nat) (hk : k ∈ G) :
      ∃ h : k - 1 < 8,
      negPref u k = (1 - t) * (-normal d1 e1 ![1, v1, w1] (headVec ⟨k - 1, h⟩)) +
        t * (-normal d2 e2 ![1, v2, w2] (headVec ⟨k - 1, h⟩)) := by
    obtain ⟨_, h, hg⟩ := (hG_mem k).mp hk
    refine ⟨h, ?_⟩
    have hc := (hpref_x.2 ⟨k - 1, h⟩).2
    have hm0 : margin u a b t (headVec ⟨k - 1, h⟩) = 0 := (mul_eq_zero.mp hc).resolve_left hg.ne'
    rw [margin_value, ha_eq, hb_eq, price_headVec_eq_neg_negPref] at hm0
    have hk1 : (⟨k - 1, h⟩ : Fin 8).val + 1 = k := by
      have := (hG_ok k hk).1; dsimp only; omega
    rw [hk1] at hm0
    linarith
  -- Also whenever `k ∈ G`, if `k = 6` then `lam 6 < lam 5` (since `gap lam 5 > 0`).
  have hgap_prefix_eq (k : Nat) (hk : k ∈ G) :
      negPref u k = (1 - t) * prefixF v1 w1 (k - 1) + t * prefixF v2 w2 (k - 1) := by
    obtain ⟨h, heq⟩ := hgap_eq k hk
    have hcond : (⟨k - 1, h⟩ : Fin 8).val ≠ 5 ∨ lam 6 < lam 5 := by
      by_cases hk6 : k = 6
      · right
        subst hk6
        have hpos : 0 < lam 5 - lam 6 := hG_pos_lam 6 hk h
        linarith only [hpos]
      · left; dsimp only; have := (hG_ok k hk).1; omega
    rw [heq,
      kernel_prefix_eq hde1 hker1 (fun h' => (h1_7 h').2) (fun h' => (h1_6 h').1) ⟨k - 1, h⟩ hcond,
      kernel_prefix_eq hde2 hker2 (fun h' => (h2_7 h').2) (fun h' => (h2_6 h').1) ⟨k - 1, h⟩ hcond]
  -- Helper: discharge via `FirstSixCert.six_check_of_profile` + `six_common_to_target` + `contradiction_from_target`.
  have finish_profile (two : Bool) (hmem : (two, G) ∈ FirstSix.Cert.profiles)
      (hhyp : SixHypothesis two G u) : False := by
    have hgoal := six_check_of_profile hmem hhyp
    unfold SixGoal at hgoal
    have htarget := six_common_to_target hw
      ⟨by unfold squareSum; linarith only [hgoal.1],
       by unfold squareSum; linarith only [hgoal.2]⟩
    exact contradiction_from_target hw hsq hu8_lt htarget hproj
  -- Now split on `Residual x`: either `5 ≤ ties x` (`G.length ≤ 3`) or `3 ≤ ties x ∧ x 5 ≠ x 6 ∧ both active` (`G.length ≤ 5`, `6 ∈ G`).
  -- Even cleaner: check whether BOTH `H lam 5 6` and `H lam 6 5` are active with `6 ∈ G` (Type D)
  -- or only one kernel exists (Type S)!
  by_cases hD : 6 ∈ G ∧ Active (H x 5 6) ∧ Active (H x 6 5)
  · -- Type D case (`6 ∈ G`, `lam 6 < lam 5`, both tests active, `G.length ≤ 5`).
    obtain ⟨h6_mem, hact7, hact6⟩ := hD
    have hlen5 : G.length ≤ 5 := by
      rcases hres.2.2.2.2.2.2 with h5 | ⟨h3, _, _, _⟩ <;> omega
    have h56_lt : lam 6 < lam 5 := by
      have hg : 0 < lam 5 - lam 6 := hG_pos_lam 6 h6_mem (by omega)
      linarith only [hg]
    -- Extract the unique normalized kernels `(1, v6, w6)` of `H lam 6 5` and `(1, V7, W7)` of `H lam 5 6`.
    have hex_act {d e : Fin 9} (hde : (d = 5 ∧ e = 6) ∨ (d = 6 ∧ e = 5)) (hact : Active (H x d e)) :
        ∃ v w : ℝ, 0 ≤ w ∧ w ≤ v ∧ v ≤ 1 ∧ H lam d e *ᵥ ![1, v, w] = 0 ∧ 0.66 < v ^ 2 + w ^ 2 := by
      obtain ⟨p, hp, hne⟩ := hact
      have hd1 : (1 : Fin 9) ≤ d := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hp0 : p 0 ≠ 0 := fun h0 => hne (ker_first hx_feas hx70 hd1 p hp h0)
      let q := (p 0)⁻¹ • p
      have hq0 : q 0 = 1 := inv_mul_cancel₀ hp0
      have hqk : H lam d e *ᵥ q = 0 := by
        change H (inv8 • x) d e *ᵥ ((p 0)⁻¹ • p) = 0
        rw [H_scale, smul_mulVec, mulVec_smul, hp, smul_zero, smul_zero]
      have hord := kernel_ordered hlam_feas hlam70 hde hqk hq0
      have hq_eq : q = ![1, q 1, q 2] := by funext i; fin_cases i <;> simp [hq0]
      rw [hq_eq] at hqk
      have h66 : 0.66 < q 1 ^ 2 + q 2 ^ 2 := by
        rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact lem_six_kernel_7 ⟨hscaled, hord.1, hord.2.1, hord.2.2, hqk⟩
        · exact lem_six_kernel_6 ⟨hscaled, hord.1, hord.2.1, hord.2.2, hqk⟩
      exact ⟨q 1, q 2, hord.1, hord.2.1, hord.2.2, hqk, h66⟩
    obtain ⟨v6, w6, hw6_0, hw6_v, hv6_1, hker6, h66_6⟩ := hex_act (Or.inr ⟨rfl, rfl⟩) hact6
    obtain ⟨V7, W7, hW7_0, hW7_V, hV7_1, hker7, h66_7⟩ := hex_act (Or.inl ⟨rfl, rfl⟩) hact7
    -- Uniqueness: `(v1, w1)` and `(v2, w2)` are each equal to either `(v6, w6)` or `(V7, W7)`.
    have uniq_ker {d e : Fin 9} {va wa vb wb : ℝ}
        (hde : (d = 5 ∧ e = 6) ∨ (d = 6 ∧ e = 5))
        (ha' : H lam d e *ᵥ ![1, va, wa] = 0) (hb' : H lam d e *ᵥ ![1, vb, wb] = 0) :
        va = vb ∧ wa = wb := by
      have hd1 : (1 : Fin 9) ≤ d := by rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have h0 := ker_first hlam_feas hlam70 hd1 (![1, va, wa] - ![1, vb, wb])
        (by rw [mulVec_sub, ha', hb', sub_self]) (by simp)
      have h1 := congrFun h0 1; have h2 := congrFun h0 2
      simp at h1 h2; exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
    have h1_match : (v1 = V7 ∧ w1 = W7) ∨ (v1 = v6 ∧ w1 = w6) := by
      rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (uniq_ker (Or.inl ⟨rfl, rfl⟩) hker1 hker7)
      · exact Or.inr (uniq_ker (Or.inr ⟨rfl, rfl⟩) hker1 hker6)
    have h2_match : (v2 = V7 ∧ w2 = W7) ∨ (v2 = v6 ∧ w2 = w6) := by
      rcases hde2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (uniq_ker (Or.inl ⟨rfl, rfl⟩) hker2 hker7)
      · exact Or.inr (uniq_ker (Or.inr ⟨rfl, rfl⟩) hker2 hker6)
    have hVW1 : 1 ≤ V7 * (V7 + W7) := by
      have hr0 := congrFun hker7 0; have hr1 := congrFun hker7 1
      simp [H, mulVec, dotProduct, Fin.sum_univ_three, hlam8, hlam7, hlam6] at hr0 hr1
      have hC : 0 ≤ lam 2 - lam 4 := by linarith [hlam_feas.1 (show (2 : Fin 9) ≤ 4 by decide)]
      have hBA : lam 1 - lam 5 ≤ lam 0 - 1 := by
        linarith [hlam_feas.1 (show (0 : Fin 9) ≤ 1 by decide),
          hlam_feas.1 (show (5 : Fin 9) ≤ 8 by decide), hlam8]
      have hA_le : lam 0 - 1 ≤ 2 * V7 := by nlinarith only [hr1, hC, hW7_0]
      have hV_nn : 0 ≤ V7 := hW7_0.trans hW7_V
      nlinarith only [hr0, hA_le, hBA, hW7_0, hV_nn]
    have hnd6 : NoDom G v6 w6 :=
      noDom_of_active hlam_feas hG_ne (fun k hk => ⟨(hG_ok k hk).1, by linarith [(hG_ok k hk).2]⟩)
        hG_zero_lam hG_pos_lam hker6 (kernel_prefix_le (Or.inr ⟨rfl, rfl⟩))
    have hnd7 : NoDom G V7 W7 :=
      noDom_of_active hlam_feas hG_ne (fun k hk => ⟨(hG_ok k hk).1, by linarith [(hG_ok k hk).2]⟩)
        hG_zero_lam hG_pos_lam hker7 (kernel_prefix_le (Or.inl ⟨rfl, rfl⟩))
    refine finish_profile true (mem_profiles_D hG_sub h6_mem hlen5) ⟨hcontact, ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨v6, w6, V7, W7, hw6_0, hw6_v, hv6_1, hW7_0, hW7_V, hV7_1,
      by linarith only [h66_6], by linarith only [h66_7],
      kernel_parabola_6 hlam_feas h56_lt hker6,
      kernel_parabola_7 hlam_feas h56_lt hker7,
      kernel_typeD_relation h56_lt hker6 hker7,
      hVW1, hnd6, hnd7, fun k hk => ?_⟩
    have heq := hgap_prefix_eq k hk
    have hm1 : min (prefixF v6 w6 (k - 1)) (prefixF V7 W7 (k - 1)) ≤ prefixF v1 w1 (k - 1) := by
      rcases h1_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact min_le_right _ _
      · exact min_le_left _ _
    have hm2 : min (prefixF v6 w6 (k - 1)) (prefixF V7 W7 (k - 1)) ≤ prefixF v2 w2 (k - 1) := by
      rcases h2_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact min_le_right _ _
      · exact min_le_left _ _
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ht2 : 0 ≤ t := ht.1
    nlinarith
  · -- Type S case: `5 ≤ ties x` (`G.length ≤ 3`), and `(v1, w1) = (v2, w2)`!
    have hlen3 : G.length ≤ 3 := by
      rcases hres.2.2.2.2.2.2 with h5 | ⟨_, hx56, ha7, ha6⟩
      · omega
      · exfalso; apply hD
        have h6m : 6 ∈ G := by
          apply (hG_mem 6).mpr ⟨by decide, by omega, ?_⟩
          have hle := hx_feas.1 (show (5 : Fin 9) ≤ 6 by decide)
          exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hx56))
        exact ⟨h6m, ha7, ha6⟩
    -- Prove `(v1, w1) = (v2, w2)`: either `lam 5 = lam 6` (so `H lam 5 6 = H lam 6 5`)
    -- or `6 ∈ G` and only one of `H x 5 6`, `H x 6 5` is active!
    have hsame : v1 = v2 ∧ w1 = w2 := by
      by_cases h56 : lam 5 = lam 6
      · have hH_eq : H lam 6 5 = H lam 5 6 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [H, h56]
        have hk1 : H lam 5 6 *ᵥ ![1, v1, w1] = 0 := by
          rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hker1
          · rwa [← hH_eq]
        have hk2 : H lam 5 6 *ᵥ ![1, v2, w2] = 0 := by
          rcases hde2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hker2
          · rwa [← hH_eq]
        have h0 := ker_first hlam_feas hlam70 (show (1 : Fin 9) ≤ 5 by decide) (![1, v1, w1] - ![1, v2, w2])
          (by rw [mulVec_sub, hk1, hk2, sub_self]) (by simp)
        have h1 := congrFun h0 1; have h2 := congrFun h0 2
        simp at h1 h2; exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
      · have h6m : 6 ∈ G := by
          apply (hG_mem 6).mpr ⟨by decide, by omega, ?_⟩
          have hle := hlam_feas.1 (show (5 : Fin 9) ≤ 6 by decide)
          have hlt : lam 6 < lam 5 := lt_of_le_of_ne hle (Ne.symm h56)
          have hg : 0 < gap lam 5 := sub_pos.mpr hlt
          rw [hgap_scale] at hg
          exact pos_of_mul_pos_right hg hinv8_pos.le
        have hsame_de : d1 = d2 ∧ e1 = e2 := by
          have ha_of {d e : Fin 9} {v w : ℝ} (hk : H lam d e *ᵥ ![1, v, w] = 0) : Active (H x d e) := by
            refine ⟨![1, v, w], ?_, fun h => by simpa using congrFun h 0⟩
            have : H x d e *ᵥ ![1, v, w] = x 8 • (H lam d e *ᵥ ![1, v, w]) := by
              have hx_eq : x = x 8 • lam := by
                simp only [lam, inv8, smul_smul, mul_inv_cancel₀ hx8_pos.ne', one_smul]
              conv_lhs => rw [hx_eq, H_scale, smul_mulVec]
            rw [this, hk, smul_zero]
          rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hde2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact (hD ⟨h6m, ha_of hker1, ha_of hker2⟩).elim
          · exact (hD ⟨h6m, ha_of hker2, ha_of hker1⟩).elim
          · exact ⟨rfl, rfl⟩
        rcases hsame_de with ⟨rfl, rfl⟩
        have hd1 : (1 : Fin 9) ≤ d1 := by rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have h0 := ker_first hlam_feas hlam70 hd1 (![1, v1, w1] - ![1, v2, w2])
          (by rw [mulVec_sub, hker1, hker2, sub_self]) (by simp)
        have h1 := congrFun h0 1; have h2 := congrFun h0 2
        simp at h1 h2; exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
    rcases hsame with ⟨rfl, rfl⟩
    -- Check the 3 exceptional Type S cases: `G = [2]`, `G = [1, 2]`, `G = [5]`.
    by_cases hG2 : G = [2] ∨ G = [1, 2]
    · -- Exceptional spikes case (`lem_spikes`): `lam 2 = ... = lam 8 = 1`!
      have hlam2_to_8 : lam 2 = 1 ∧ lam 3 = 1 ∧ lam 4 = 1 ∧ lam 5 = 1 := by
        have hz2 : lam 2 - lam 3 = 0 := hG_zero_lam 2 (by rcases hG2 with h | h <;> simp [h])
        have hz3 : lam 3 - lam 4 = 0 := hG_zero_lam 3 (by rcases hG2 with h | h <;> simp [h])
        have hz4 : lam 4 - lam 5 = 0 := hG_zero_lam 4 (by rcases hG2 with h | h <;> simp [h])
        have hz5 : lam 5 - lam 6 = 0 := hG_zero_lam 5 (by rcases hG2 with h | h <;> simp [h])
        exact ⟨by linarith only [hz2, hz3, hz4, hz5, hlam6],
               by linarith only [hz3, hz4, hz5, hlam6],
               by linarith only [hz4, hz5, hlam6],
               by linarith only [hz5, hlam6]⟩
      have hH_eq : H lam d1 e1 = !![(2 : ℝ), 1 - lam 0, 1 - lam 1;
          1 - lam 0, 2, 0; 1 - lam 1, 0, 2] := by
        rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [H, hlam8, hlam7, hlam6, hlam2_to_8.1, hlam2_to_8.2.1,
              hlam2_to_8.2.2.1, hlam2_to_8.2.2.2]
      rw [hH_eq] at hker1
      have hr0 := congrFun hker1 0; have hr1 := congrFun hker1 1; have hr2 := congrFun hker1 2
      simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hr0 hr1 hr2
      have hlam0_eq : lam 0 = 1 + 2 * v1 := by linarith
      have hlam1_eq : lam 1 = 1 + 2 * w1 := by linarith
      have hv1w1_sq : v1 ^ 2 + w1 ^ 2 = 1 := by nlinarith
      let n : ℝ := v1 / 2
      let m : ℝ := w1 / 2
      have hnm : n ^ 2 + m ^ 2 = 1 / 4 := by dsimp only [n, m]; linarith
      have hmn : m ≤ n := by dsimp only [n, m]; linarith
      have hlam_eq : ∀ i : Fin 9, lam i =
          if i = 0 then 1 + 4 * n else if i = 1 then 1 + 4 * m else 1 := by
        intro i; fin_cases i <;>
          simp [hlam0_eq, hlam1_eq, hlam2_to_8.1, hlam2_to_8.2.1, hlam2_to_8.2.2.1,
            hlam2_to_8.2.2.2, hlam6, hlam7, hlam8, n, m] <;> ring
      have hu8_le5 : u 8 ≤ 0.5 := by
        have h1 : 1 / (1 + v1 ^ 2 + w1 ^ 2) = 1 / 2 := by rw [add_assoc, hv1w1_sq]; norm_num
        linarith [hu8_le_mix]
      have hu01_eq : u 0 = -n ∧ u 1 = -m := by
        have h2m : 2 ∈ G := by rcases hG2 with h | h <;> simp [h]
        have hg2 := hgap_prefix_eq 2 h2m
        have hpf1 : prefixF v1 w1 1 = (v1 + w1) / 2 := by
          unfold prefixF; rw [add_assoc, hv1w1_sq]; norm_num
        have hsum01 : u 0 + u 1 = -(n + m) := by
          have hnp : negPref u 2 = -(u 0 + u 1) := by
            unfold negPref; simp [Fin.sum_univ_succ]
          rw [hnp, hpf1] at hg2
          dsimp only [n, m]; linarith
        rcases hG2 with h | h
        · -- `G = [2]`: `lam 0 = lam 1`, so `v1 = w1` (`n = m`), and `u 0 ≥ -n` from `Prefix` at `0`.
          have hz0 : lam 0 - lam 1 = 0 := hG_zero_lam 0 (by simp [h])
          have hnm_eq : n = m := by dsimp only [n, m]; linarith
          have hp0 := (hpref_x.2 0).1
          rw [margin_value, ha_eq, hb_eq, price_headVec_eq_neg_negPref] at hp0
          have hpf0 : -normal d1 e1 ![1, v1, w1] (headVec 0) = n := by
            rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [neg_normal_56_headVec]; simp [prefixF, add_assoc, hv1w1_sq, n]; ring
            · rw [neg_normal_65_headVec]; simp [prefixF, add_assoc, hv1w1_sq, n]; ring
          have hpf0' : -normal d2 e2 ![1, v1, w1] (headVec 0) = n := by
            rcases hde2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [neg_normal_56_headVec]; simp [prefixF, add_assoc, hv1w1_sq, n]; ring
            · rw [neg_normal_65_headVec]; simp [prefixF, add_assoc, hv1w1_sq, n]; ring
          have hnp1 : negPref u 1 = -u 0 := by unfold negPref; simp
          rw [show ((0 : Fin 8).val + 1) = 1 from rfl, hnp1,
            show normal d1 e1 ![1, v1, w1] (headVec 0) = -n by linarith only [hpf0],
            show normal d2 e2 ![1, v1, w1] (headVec 0) = -n by linarith only [hpf0']] at hp0
          have hu0_ge_n : -n ≤ u 0 := by linarith only [hp0]
          have hu01_le : u 0 ≤ u 1 := hw.2.1 (by decide)
          exact ⟨by linarith only [hu0_ge_n, hu01_le, hsum01, hnm_eq],
                 by linarith only [hu0_ge_n, hu01_le, hsum01, hnm_eq]⟩
        · -- `G = [1, 2]`: gap 1 is also active!
          have h1m : 1 ∈ G := by simp [h]
          have hg1 := hgap_prefix_eq 1 h1m
          have hpf0 : prefixF v1 w1 0 = n := by
            simp only [prefixF]; rw [add_assoc, hv1w1_sq]; dsimp only [n]; ring
          have hnp1 : negPref u 1 = -u 0 := by unfold negPref; simp
          rw [hnp1, hpf0] at hg1
          exact ⟨by linarith only [hg1], by linarith only [hg1, hsum01]⟩
      have h3hyp : ThreeLargestHyp u :=
        ⟨fun _ => Three.three_largest_second_neg hw.1 hw.2.1 hw.2.2.2,
         fun h => by
           have h' := Three.three_largest_380 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 (by linarith only [h])
           have hsq' : (1 - 2 * -u 0) ^ 2 = (1 + 2 * u 0) ^ 2 := by ring
           rw [hsq'] at h'; linarith only [h'],
         fun h => by
           have h' := Three.three_largest_395 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 (by linarith only [h])
           have hsq' : (1 - 2 * -u 0) ^ 2 = (1 + 2 * u 0) ^ 2 := by ring
           rw [hsq'] at h'; linarith only [h']⟩
      have hsp := lem_spikes hw hsq.le (balanced_scale hbal inv8) h3hyp
        (by dsimp only [m]; linarith [hw1_0]) hmn hnm
        hu01_eq.1 hu01_eq.2 hu8_le5 hlam_eq
      exact contradiction_from_target hw hsq hu8_lt hsp.2 hproj
    · by_cases hG5 : G = [5]
      · -- Exceptional single fifth gap (`lem_five_gap`): `lam = (1+A,...,1+A, 1,1,1,1)`.
        have hlam_eq_blocks : lam 0 = lam 1 ∧ lam 1 = lam 2 ∧ lam 2 = lam 3 ∧ lam 3 = lam 4 ∧
            lam 5 = 1 := by
          have hz0 : lam 0 - lam 1 = 0 := hG_zero_lam 0 (by simp [hG5])
          have hz1 : lam 1 - lam 2 = 0 := hG_zero_lam 1 (by simp [hG5])
          have hz2 : lam 2 - lam 3 = 0 := hG_zero_lam 2 (by simp [hG5])
          have hz3 : lam 3 - lam 4 = 0 := hG_zero_lam 3 (by simp [hG5])
          have hz5 : lam 5 - lam 6 = 0 := hG_zero_lam 5 (by simp [hG5])
          exact ⟨by linarith only [hz0], by linarith only [hz1], by linarith only [hz2],
                 by linarith only [hz3], by linarith only [hz5, hlam6]⟩
        set A := lam 0 - 1
        have hA_pos : 0 < A := by linarith
        set c := A⁻¹
        have hc_pos : 0 < c := inv_pos.mpr hA_pos
        let xfive : Spec := c • lam
        have hxfive_eq : ∀ i : Fin 9, xfive i = if i.val < 5 then 1 + c else c := by
          intro i
          have hcl0 : c * lam 0 = 1 + c := by
            have h1 : lam 0 = 1 + A := by dsimp only [A]; ring
            rw [h1]; dsimp only [c]; field_simp [hA_pos.ne']; ring
          fin_cases i <;>
            simp [xfive, Pi.smul_apply, smul_eq_mul, ← hlam_eq_blocks.2.2.2.1,
              ← hlam_eq_blocks.2.2.1, ← hlam_eq_blocks.2.1, ← hlam_eq_blocks.1,
              hlam_eq_blocks.2.2.2.2, hlam6, hlam7, hlam8, hcl0]
        have hker_five : H xfive 5 6 *ᵥ ![1, v1, w1] = 0 := by
          have hH_same : H lam d1 e1 = H lam 5 6 := by
            rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · ext i j; fin_cases i <;> fin_cases j <;> simp [H, hlam_eq_blocks.2.2.2.2, hlam6]
          rw [hH_same] at hker1
          change H (c • lam) 5 6 *ᵥ ![1, v1, w1] = 0
          rw [H_scale, smul_mulVec, hker1, smul_zero]
        have hr0 := congrFun hker_five 0
        have hr1 := congrFun hker_five 1
        have hr2 := congrFun hker_five 2
        simp only [H, hxfive_eq, mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at hr0 hr1 hr2
        norm_num at hr0 hr1 hr2
        have hv1_eq : 2 * c * v1 = 1 := by linarith
        have hw1_eq : 2 * (1 + c) * w1 = 1 := by linarith
        have hvw_eq : v1 + w1 = 2 * c := by linarith
        have hroot : 4 * c ^ 3 + 4 * c ^ 2 - 2 * c - 1 = 0 := by
          have h1 : 4 * c * (1 + c) * (v1 + w1) = 4 * c * (1 + c) * (2 * c) := by rw [hvw_eq]
          have h2 : 4 * c * (1 + c) * (v1 + w1) = 2 * (1 + c) * (2 * c * v1) + 2 * c * (2 * (1 + c) * w1) := by ring
          rw [h2, hv1_eq, hw1_eq] at h1; linarith
        obtain ⟨hc_lo, hc_hi⟩ := five_gap_cubic_bounds hc_pos hroot
        have hv1_lo : 0.8545 < v1 := by nlinarith
        have hv1_hi : v1 < 0.855 := by nlinarith
        have hw1_lo : 0.3154 < w1 := by nlinarith
        have hw1_hi : w1 < 0.3155 := by nlinarith
        have hden_gt : 1.829 < 1 + v1 ^ 2 + w1 ^ 2 := by nlinarith
        have hu8_hi : u 8 ≤ 0.547 := by
          have h1 : 1 / (1 + v1 ^ 2 + w1 ^ 2) < 0.547 := by
            rw [div_lt_iff₀ (by linarith)]; linarith
          linarith [hu8_le_mix]
        -- `u 0 + u 1 + u 2 + u 3 + u 4 = -c`: since `xfive = c • 1 + headVec 4` and `price xfive u = 0`!
        have hprice_x0 : price x u = 0 :=
          ((normal_certificate_iff hx_feas hx70 hw.2.2.1).mp ⟨a, b, ha, hb, t, ht, hpref_x⟩).2
        have hN5 : u 0 + u 1 + u 2 + u 3 + u 4 = -c := by
          have hpf : price xfive u = 0 := by
            have hxf : xfive = (c * inv8) • x := by
              dsimp only [xfive, lam]; rw [smul_smul]
            rw [hxf, price_scale, hprice_x0, mul_zero]
          have hdecomp : xfive = c • (1 : Spec) + headVec 4 := by
            funext i; rw [hxfive_eq i]; unfold headVec
            fin_cases i <;> simp <;> ring
          rw [hdecomp] at hpf
          have h1 : price (c • (1 : Spec) + headVec 4) u = c * total u + price (headVec 4) u := by
            simp only [price, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
              mul_one, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, total]
          rw [h1, hw.2.2.1, mul_one] at hpf
          have h4 : price (headVec 4) u = u 0 + u 1 + u 2 + u 3 + u 4 := by
            unfold price headVec; simp [Fin.sum_univ_succ]; ring
          linarith
        -- `u 4 ≤ 0.15` from `Prefix` at `headVec 3`.
        have hu4_hi : u 4 ≤ 0.15 := by
          have hp3 := (hpref_x.2 3).1
          rw [margin_value, ha_eq, hb_eq, price_headVec_eq_neg_negPref] at hp3
          have hpf3_1 : -normal d1 e1 ![1, v1, w1] (headVec 3) = prefixF v1 w1 3 := by
            rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using neg_normal_56_headVec v1 w1 3
            · simpa using neg_normal_65_headVec v1 w1 3
          have hpf3_2 : -normal d2 e2 ![1, v1, w1] (headVec 3) = prefixF v1 w1 3 := by
            rcases hde2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa using neg_normal_56_headVec v1 w1 3
            · simpa using neg_normal_65_headVec v1 w1 3
          have hnp4 : negPref u 4 = -(u 0 + u 1 + u 2 + u 3) := by
            unfold negPref; simp [Fin.sum_univ_succ]; ring
          rw [show ((3 : Fin 8).val + 1) = 4 from rfl, hnp4,
            show normal d1 e1 ![1, v1, w1] (headVec 3) = -prefixF v1 w1 3 by linarith only [hpf3_1],
            show normal d2 e2 ![1, v1, w1] (headVec 3) = -prefixF v1 w1 3 by linarith only [hpf3_2]] at hp3
          have hpf3_lt : prefixF v1 w1 3 < 0.735 := by
            simp only [prefixF]
            rw [div_lt_iff₀ (by linarith only [hden_gt])]
            nlinarith only [hv1_lo, hv1_hi, hw1_lo, hw1_hi, hden_gt]
          linarith only [hp3, hN5, hc_lo, hpf3_lt]
        have hfg := lem_five_gap hw hsq.le (balanced_scale (balanced_scale hbal inv8) c)
          hu4_nn hc_pos hroot (by linarith only [hu0_ge]) hu4_hi hu8_hi hN5 hxfive_eq
        exact contradiction_from_target hw hsq hu8_lt hfg.2 hproj
      · -- All 38 remaining Type S profiles!
        push Not at hG2
        refine finish_profile false (mem_profiles_S hG_sub hG_ne hlen3 hG2.1 hG2.2 hG5) ⟨hcontact, ?_⟩
        simp only [Bool.not_false, ↓reduceIte]
        refine ⟨v1, w1, hw1_0, hw1_v, hv1_1, by linarith only [h66_1], ?_, hnd1, fun k hk => ?_⟩
        · rcases hde1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (h1_7 ⟨rfl, rfl⟩).1
          · by_cases h56 : lam 5 = lam 6
            · exact Or.inl ((h1_6 ⟨rfl, rfl⟩).2 h56)
            · right
              have hlt : lam 6 < lam 5 :=
                lt_of_le_of_ne (hlam_feas.1 (show (5 : Fin 9) ≤ 6 by decide)) (Ne.symm h56)
              have h6m : 6 ∈ G := by
                apply (hG_mem 6).mpr ⟨by decide, by omega, ?_⟩
                have hg : 0 < gap lam 5 := sub_pos.mpr hlt
                rw [hgap_scale] at hg
                exact pos_of_mul_pos_right hg hinv8_pos.le
              have hlast : G.getLast? = some 6 := by
                have hall : ∀ L ∈ ([1, 2, 3, 4, 5, 6] : List Nat).sublists,
                    6 ∈ L → L.getLast? = some 6 := by decide
                exact hall G (List.mem_sublists.mpr hG_sub) h6m
              exact ⟨hlast, (h1_6 ⟨rfl, rfl⟩).1 hlt⟩
        · have heq := hgap_prefix_eq k hk
          linarith

#print axioms SixProjectionHyp
#print axioms kernel_ordered
#print axioms noDom_of_active
#print axioms revA_eigenvalue_ge_neg_half
#print axioms contradiction_from_target
#print axioms thm_first

end Qutrit.FirstSixAssembly
