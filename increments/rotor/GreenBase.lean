import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum

noncomputable section
namespace RotorLog
open Finset Real

abbrev Pt := ℤ × ℤ
abbrev Edge := Bool × Pt

/-- Symmetric rectangle `[-R, R] × [1, R]`. -/
def box (R : ℕ) : Finset Pt := Icc (-(R : ℤ)) R ×ˢ Icc (1 : ℤ) R

/-- Horizontal and vertical oriented edges touching `[-S, S] × [1, S]` (matching `RotorDual`). -/
def hedges (S : ℤ) : Finset Edge := {true} ×ˢ Icc (-S) (S - 1) ×ˢ Icc (0 : ℤ) S
def vedges (S : ℤ) : Finset Edge := {false} ×ˢ Icc (-S) S ×ˢ Icc (0 : ℤ) (S - 1)
def edges (S : ℤ) : Finset Edge := hedges S ∪ vedges S

/-- Real edge gradient (matches `RotorDual.grad`: south edge `(true,x,y)` goes `(x+1,y+1)→(x+1,y)`,
east edge `(false,x,y)` goes `(x,y+1)→(x+1,y+1)`). -/
def rgrad (u : Pt → ℝ) (e : Edge) : ℝ :=
  if e.1 then u (e.2.1 + 1, e.2.2 + 1) - u (e.2.1 + 1, e.2.2)
  else u (e.2.1, e.2.2 + 1) - u (e.2.1 + 1, e.2.2 + 1)

/-- Discrete negative Laplacian `4 u(v) - ∑_{w ~ v} u(w)`. -/
def lap (u : Pt → ℝ) (p : Pt) : ℝ :=
  4 * u p - u (p.1 + 1, p.2) - u (p.1 - 1, p.2) - u (p.1, p.2 + 1) - u (p.1, p.2 - 1)

/-- Discrete sine orthogonality on `{1, ..., N - 1}`. -/
lemma sine_orth {N a b : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a ∧ a < N) (hb : 1 ≤ b ∧ b < N) :
    (2 / (N : ℝ)) * ∑ k ∈ Ico 1 N,
      Real.sin (Real.pi * k * a / N) * Real.sin (Real.pi * k * b / N) =
    if a = b then 1 else 0 := by
  have hcos : ∀ m : ℤ, ∑ k ∈ range (2 * N), Real.cos (Real.pi * m * k / N) =
      if (2 * N : ℤ) ∣ m then (2 * N : ℝ) else 0 := by
    intro m
    let z : ℂ := Complex.exp (Complex.I * (Real.pi * m / N))
    have hre : ∀ k : ℕ, (z ^ k).re = Real.cos (Real.pi * m * k / N) := by
      intro k
      have hz : z ^ k = Complex.exp (Complex.I * (Real.pi * m * k / N)) := by
        dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [hz, mul_comm Complex.I,
        show (Real.pi : ℂ) * m * k / N = ((Real.pi * m * k / N : ℝ) : ℂ) by push_cast; rfl,
        Complex.exp_ofReal_mul_I_re]
    have hsum : (∑ k ∈ range (2 * N), z ^ k).re = ∑ k ∈ range (2 * N), (z ^ k).re :=
      Complex.re_sum _ _
    simp_rw [← hre, ← hsum]
    by_cases hd : (2 * N : ℤ) ∣ m
    · rcases hd with ⟨q, rfl⟩
      have hz1 : z = 1 := by
        dsimp [z]
        have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        have heq : Complex.I * (Real.pi * ((2 * N * q : ℤ) : ℂ) / N) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hN0]
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      simp [hz1]
    · have hz_ne : z ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨q, hq⟩
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        have heq : (m : ℂ) = ((2 * N * q : ℤ) : ℂ) := by
          push_cast
          have hq' := congrArg (fun w => w * (N : ℂ) / (Complex.I * Real.pi)) hq
          field_simp [hpi, hI, hN0] at hq' ⊢
          linear_combination hq'
        have hm : m = 2 * N * q := by exact_mod_cast heq
        exact hd ⟨q, hm⟩
      have hpow : z ^ (2 * N) = 1 := by
        dsimp [z]
        rw [← Complex.exp_nat_mul]
        have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        have heq : ((2 * N : ℕ) : ℂ) * (Complex.I * (Real.pi * m / N)) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hN0]
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hz_ne, hpow, sub_self, zero_div, Complex.zero_re, if_neg hd]
  have heven : ∀ m : ℤ,
      ∑ k ∈ Ico 1 N, Real.cos (Real.pi * m * k / N) =
      (∑ k ∈ range (2 * N), Real.cos (Real.pi * m * k / N) - 1 - Real.cos (Real.pi * m)) / 2 := by
    intro m
    have hsplit : ∑ k ∈ range (2 * N), Real.cos (Real.pi * m * k / N) =
        Real.cos (Real.pi * m * 0 / N) + Real.cos (Real.pi * m * N / N) +
        ∑ k ∈ Ico 1 N, Real.cos (Real.pi * m * k / N) +
        ∑ k ∈ Ico (N + 1) (2 * N), Real.cos (Real.pi * m * k / N) := by
      have h1 : range (2 * N) = Ico 0 (2 * N) := by ext k; simp
      rw [h1]
      have h0N : ∑ k ∈ Ico 0 (2 * N), Real.cos (Real.pi * m * k / N) =
          ∑ k ∈ Ico 0 N, Real.cos (Real.pi * m * k / N) +
          ∑ k ∈ Ico N (2 * N), Real.cos (Real.pi * m * k / N) :=
        (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
      rw [h0N]
      have hA : ∑ k ∈ Ico 0 N, Real.cos (Real.pi * m * k / N) =
          Real.cos (Real.pi * m * (0 : ℕ) / N) + ∑ k ∈ Ico 1 N, Real.cos (Real.pi * m * k / N) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (show 0 < N by omega)]
      have hB : ∑ k ∈ Ico N (2 * N), Real.cos (Real.pi * m * k / N) =
          Real.cos (Real.pi * m * (N : ℕ) / N) + ∑ k ∈ Ico (N + 1) (2 * N), Real.cos (Real.pi * m * k / N) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (show N < 2 * N by omega)]
      rw [hA, hB]; ring
    have hsym : ∑ k ∈ Ico (N + 1) (2 * N), Real.cos (Real.pi * m * k / N) =
        ∑ k ∈ Ico 1 N, Real.cos (Real.pi * m * k / N) := by
      refine Finset.sum_bij (fun k _ => 2 * N - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Ico] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
      · intro j hj; refine ⟨2 * N - j, ?_, ?_⟩
        · simp only [mem_Ico] at hj ⊢; omega
        · simp only [mem_Ico] at hj; omega
      · intro k hk
        simp only [mem_Ico] at hk
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        have harg : Real.pi * m * ((2 * N - k : ℕ) : ℝ) / N =
            (m : ℝ) * (2 * Real.pi) - Real.pi * m * k / N := by
          rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hN0]
        rw [harg, show (m : ℝ) * (2 * Real.pi) - Real.pi * m * k / N =
            -(Real.pi * m * k / N - (m : ℝ) * (2 * Real.pi)) by ring,
          Real.cos_neg, Real.cos_sub_int_mul_two_pi]
    have h0 : Real.cos (Real.pi * m * (0 : ℕ) / N) = 1 := by simp
    have hN' : Real.cos (Real.pi * m * (N : ℕ) / N) = Real.cos (Real.pi * m) := by
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      congr 1; field_simp [hN0]
    simp only [Nat.cast_zero] at hsplit h0
    rw [hsplit, h0, hN', hsym]; ring
  have hprod : ∀ k : ℕ,
      Real.sin (Real.pi * k * a / N) * Real.sin (Real.pi * k * b / N) =
      (Real.cos (Real.pi * ((a : ℤ) - b) * k / N) -
       Real.cos (Real.pi * ((a : ℤ) + b) * k / N)) / 2 := by
    intro k
    rw [Real.cos_sub_cos]
    push_cast
    have h1 : (Real.pi * ((a : ℝ) - b) * k / N + Real.pi * ((a : ℝ) + b) * k / N) / 2 =
        Real.pi * k * a / N := by ring
    have h2 : (Real.pi * ((a : ℝ) - b) * k / N - Real.pi * ((a : ℝ) + b) * k / N) / 2 =
        -(Real.pi * k * b / N) := by ring
    rw [h1, h2, Real.sin_neg]; ring
  have hdiff_cos : Real.cos (Real.pi * ((a : ℤ) - b)) = Real.cos (Real.pi * ((a : ℤ) + b)) := by
    have heq : Real.pi * ((a : ℤ) + b) = Real.pi * ((a : ℤ) - b) + (b : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  have hsum_eq : ∑ k ∈ Ico 1 N,
        Real.sin (Real.pi * k * a / N) * Real.sin (Real.pi * k * b / N) =
      (∑ k ∈ Ico 1 N, Real.cos (Real.pi * ((a : ℤ) - b) * k / N) -
       ∑ k ∈ Ico 1 N, Real.cos (Real.pi * ((a : ℤ) + b) * k / N)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => hprod k
  have he1 := heven ((a : ℤ) - b)
  have he2 := heven ((a : ℤ) + b)
  have hc1 := hcos ((a : ℤ) - b)
  have hc2 := hcos ((a : ℤ) + b)
  push_cast at hsum_eq he1 he2 hc1 hc2 hdiff_cos
  rw [hsum_eq, he1, he2, hdiff_cos, hc1, hc2]
  have hndvd_add : ¬ (2 * N : ℤ) ∣ ((a : ℤ) + b) := by
    rintro ⟨q, hq⟩
    have h1 : (2 : ℤ) ≤ (a : ℤ) + b := by omega
    have h2 : (a : ℤ) + b < 2 * (N : ℤ) := by omega
    rcases le_or_gt q 0 with hq0 | hq1 <;> nlinarith
  rw [if_neg hndvd_add]
  by_cases hab : a = b
  · subst hab
    have hd : (2 * N : ℤ) ∣ ((a : ℤ) - a) := by simp
    rw [if_pos hd, if_pos rfl]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hN0]; ring
  · have hnd : ¬ (2 * N : ℤ) ∣ ((a : ℤ) - b) := by
      rintro ⟨q, hq⟩
      have h1 : -(2 * (N : ℤ)) < (a : ℤ) - b := by omega
      have h2 : (a : ℤ) - b < 2 * (N : ℤ) := by omega
      have hne : (a : ℤ) - b ≠ 0 := by omega
      rcases lt_trichotomy q 0 with hq0 | rfl | hq1
      · nlinarith
      · simp at hq; omega
      · nlinarith
    rw [if_neg hnd, if_neg hab]
    ring

/-- The decay rate `μ(θ) > 0` satisfying `sinh(μ/2) = sin(θ/2)`, hence `cosh μ = 2 - cos θ`. -/
def mu (θ : ℝ) : ℝ :=
  2 * Real.log (Real.sin (θ / 2) + Real.sqrt (Real.sin (θ / 2) ^ 2 + 1))

lemma sinh_mu_half (θ : ℝ) : Real.sinh (mu θ / 2) = Real.sin (θ / 2) := by
  set s : ℝ := Real.sin (θ / 2)
  have hpos : 0 < s + Real.sqrt (s ^ 2 + 1) := by
    have h1 : |s| < Real.sqrt (s ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
    linarith [neg_abs_le s]
  have hprod : (s + Real.sqrt (s ^ 2 + 1)) * (Real.sqrt (s ^ 2 + 1) - s) = 1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ s ^ 2 + 1 by positivity)]
  have hexp1 : Real.exp (mu θ / 2) = s + Real.sqrt (s ^ 2 + 1) := by
    unfold mu; rw [show 2 * Real.log (s + Real.sqrt (s ^ 2 + 1)) / 2 =
      Real.log (s + Real.sqrt (s ^ 2 + 1)) by ring, Real.exp_log hpos]
  have hexp2 : Real.exp (-(mu θ / 2)) = Real.sqrt (s ^ 2 + 1) - s := by
    rw [Real.exp_neg, hexp1]
    field_simp [hpos.ne']; linarith
  rw [Real.sinh_eq, hexp1, hexp2]; ring

lemma mu_pos {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Real.pi) : 0 < mu θ := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have harg : 1 < Real.sin (θ / 2) + Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := by
    have : (1 : ℝ) ≤ Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  unfold mu; linarith [Real.log_pos harg]

lemma cosh_mu (θ : ℝ) : Real.cosh (mu θ) = 2 - Real.cos θ := by
  have h1 : Real.cosh (mu θ) = 1 + 2 * (Real.sinh (mu θ / 2)) ^ 2 := by
    rw [show mu θ = 2 * (mu θ / 2) by ring, Real.cosh_two_mul, Real.cosh_sq']; ring
  rw [h1, sinh_mu_half]
  have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    rw [this, Real.cos_sq']; ring
  linarith

lemma mu_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) : θ / Real.pi ≤ mu θ := by
  have hs : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (show θ / 2 ≤ Real.pi / 2 by linarith)
    calc θ / Real.pi = 2 / Real.pi * (θ / 2) := by ring
      _ ≤ Real.sin (θ / 2) := h
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one _
  have hhalf_nn : 0 ≤ mu θ / 2 := by
    have harg : 1 ≤ Real.sin (θ / 2) + Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := by
      have : (1 : ℝ) ≤ Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
      linarith
    unfold mu; linarith [Real.log_nonneg harg]
  have hexp_ge : (2.5 : ℝ) ≤ Real.exp 1 := by
    have h1 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    have h2 : (7 / 6 : ℝ) ^ 6 ≤ (Real.exp (1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
    have h3 : (Real.exp (1 / 6)) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3] at h2; norm_num at h2; linarith
  have hexp_le : Real.exp 1 ≤ 3 := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have h2 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
    have h3 : (Real.exp (-1 / 6)) ^ 6 = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
    rw [h3] at h2
    have h4 : Real.exp 1 ≤ ((5 / 6 : ℝ) ^ 6)⁻¹ := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < (5 / 6 : ℝ) ^ 6) h2
      simpa using this
    norm_num at h4; linarith
  have hhalf_le : mu θ / 2 ≤ 1 := by
    have hsq : Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) ≤ 1.5 := by
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    have hpos : 0 < Real.sin (θ / 2) + Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := by
      have : (1 : ℝ) ≤ Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have hle_e : Real.sin (θ / 2) + Real.sqrt (Real.sin (θ / 2) ^ 2 + 1) ≤ Real.exp 1 := by
      linarith [hexp_ge]
    unfold mu; linarith [Real.log_le_log hpos hle_e, Real.log_exp 1]
  have hsinh_le_two : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.sinh u ≤ 2 * u := by
    intro u hu0 hu1
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t => 2 * t - Real.sinh t) (2 - Real.cosh x) x := by
      intro x
      have h1' : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have h2' : HasDerivAt (fun t : ℝ => Real.sinh t) (Real.cosh x) x := Real.hasDerivAt_sinh x
      exact h1'.sub h2'
    have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 - Real.cosh x := by
      intro x ⟨hx0, hx1⟩
      have h1e : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
      have h2e : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.cosh_eq]; linarith [hexp_le]
    have hmono : MonotoneOn (fun t => 2 * t - Real.sinh t) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (by fun_prop)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x).deriv]
          exact hnonneg x (interior_subset hx))
    have h0' := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    simp only [mul_zero, Real.sinh_zero, sub_zero] at h0'
    linarith
  have hstep := hsinh_le_two (mu θ / 2) hhalf_nn hhalf_le
  rw [sinh_mu_half] at hstep
  linarith

lemma sinh_sub_le_exp_mul {a b : ℝ} (hb : 0 ≤ b) (_hab : b ≤ a) :
    Real.sinh (a - b) ≤ Real.exp (-b) * Real.sinh a := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp (-b) * Real.exp a = Real.exp (a - b) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-b) * Real.exp (-a) = Real.exp (-(a + b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(a + b)) ≤ Real.exp (-(a - b)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

lemma one_sub_exp_neg_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) h1
  have h3 : u / 2 + 1 / (1 + u) ≤ 1 := by
    have hpos : (0 : ℝ) < 1 + u := by linarith
    rw [div_add_div _ _ (by norm_num) hpos.ne', div_le_one (by positivity)]
    nlinarith
  linarith

lemma geom_exp_bound {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (N : ℕ) :
    ∑ k ∈ Ico 1 N, Real.exp (-α * k) ≤ 2 / α := by
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle : ∑ k ∈ Ico 1 N, Real.exp (-α * k) ≤ ∑ k ∈ range N, (Real.exp (-α)) ^ k := by
    have hconv : ∀ k : ℕ, Real.exp (-α * k) = (Real.exp (-α)) ^ k := by
      intro k; rw [← Real.exp_nat_mul]; congr 1; ring
    simp_rw [hconv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega)
      (fun _ _ _ => pow_nonneg (Real.exp_pos _).le _)
  have hgeom : ∑ k ∈ range N, (Real.exp (-α)) ^ k ≤ 1 / (1 - Real.exp (-α)) := by
    rw [geom_sum_eq hlt.ne, show ((Real.exp (-α)) ^ N - 1) / (Real.exp (-α) - 1) =
      (1 - (Real.exp (-α)) ^ N) / (1 - Real.exp (-α)) by
      field_simp [show Real.exp (-α) - 1 ≠ 0 by linarith, show 1 - Real.exp (-α) ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-α)).le N]) (by linarith)
  have hden := one_sub_exp_neg_ge h0.le h1
  calc ∑ k ∈ Ico 1 N, Real.exp (-α * k)
      ≤ 1 / (1 - Real.exp (-α)) := hle.trans hgeom
    _ ≤ 1 / (α / 2) := one_div_le_one_div_of_le (by linarith) hden
    _ = 2 / α := by ring

/-- Exact `x`-sine-sinh formula for the discrete Dirichlet Green's function on `box R`. -/
def GR (R : ℕ) (p : Pt) : ℝ :=
  if p ∈ box R then
    let N : ℕ := 2 * R + 2
    (1 / ((R : ℝ) + 1)) * ∑ k ∈ Ico 1 N,
      let θ := Real.pi * k / N
      Real.sin (θ * (p.1 + (R : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
        (Real.sinh (mu θ * ((R : ℝ) + 1 - p.2)) / Real.sinh (mu θ * ((R : ℝ) + 1)))
  else 0

/-- Exact `y`-sine-sinh formula for the discrete Dirichlet Green's function on `box R`. -/
def GRy (R : ℕ) (p : Pt) : ℝ :=
  if p ∈ box R then
    let M : ℕ := R + 1
    (2 / (M : ℝ)) * ∑ j ∈ Ico 1 M,
      let φ := Real.pi * j / M
      Real.sin (φ * p.2) * Real.sin φ *
        (Real.sinh (mu φ * ((M : ℝ) - |p.1|)) /
          (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (M : ℝ))))
  else 0

lemma GR_off {R : ℕ} {p : Pt} (hp : p ∉ box R) : GR R p = 0 := by
  simp [GR, hp]

lemma GRy_off {R : ℕ} {p : Pt} (hp : p ∉ box R) : GRy R p = 0 := by
  simp [GRy, hp]

/-- Correct boundary form: `GR_raw` vanishes at `x = ±(R+1)` and `y = R+1`, and equals `δ_{x,0}` at `y = 0`. -/
private def GR_raw (R : ℕ) (x y : ℤ) : ℝ :=
  (1 / ((R : ℝ) + 1)) * ∑ k ∈ Ico 1 (2 * R + 2),
    let θ := Real.pi * k / (2 * R + 2 : ℕ)
    Real.sin (θ * (x + (R : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
      (Real.sinh (mu θ * ((R : ℝ) + 1 - y)) / Real.sinh (mu θ * ((R : ℝ) + 1)))

private lemma GR_eq_raw_of_pos (R : ℕ) (x y : ℤ)
    (hx : -(R : ℤ) - 1 ≤ x ∧ x ≤ R + 1) (hy : 1 ≤ y ∧ y ≤ R + 1) :
    GR R (x, y) = GR_raw R x y := by
  by_cases hm : (x, y) ∈ box R
  · simp [GR, GR_raw, hm]
  · rw [GR_off hm]; unfold GR_raw; symm; apply mul_eq_zero_of_right; apply Finset.sum_eq_zero
    intro k hk
    simp only [box, mem_product, mem_Icc, not_and_or, not_le] at hm
    rcases hm with (h1 | h2) | (h3 | h4)
    · have hxx : x = -(R : ℤ) - 1 := by omega
      rw [hxx]; push_cast
      rw [show -((R : ℝ)) - 1 + (R : ℝ) + 1 = 0 by ring, mul_zero, Real.sin_zero]; ring
    · have hxx : x = (R : ℤ) + 1 := by omega
      rw [hxx]; dsimp only; push_cast
      have harg : Real.pi * k / (2 * (R : ℝ) + 2) * ((R : ℝ) + 1 + (R : ℝ) + 1) =
          (k : ℝ) * Real.pi := by
        field_simp; ring
      rw [harg, Real.sin_nat_mul_pi]; ring
    · omega
    · have hyy : y = (R : ℤ) + 1 := by omega
      rw [hyy]; push_cast; simp

private lemma GR_raw_zero (R : ℕ) (x : ℤ) (hx : -(R : ℤ) ≤ x ∧ x ≤ R) :
    GR_raw R x 0 = if x = 0 then 1 else 0 := by
  unfold GR_raw
  let N : ℕ := 2 * R + 2
  have h1 : ∀ k ∈ Ico 1 N,
      Real.sin (Real.pi * k / (N : ℝ) * ((x : ℝ) + (R : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
        (Real.sinh (mu (Real.pi * k / N) * ((R : ℝ) + 1 - (0 : ℤ))) /
          Real.sinh (mu (Real.pi * k / N) * ((R : ℝ) + 1))) =
      Real.sin (Real.pi * k * ((x + R + 1).toNat : ℕ) / N) *
        Real.sin (Real.pi * k * (R + 1 : ℕ) / N) := by
    intro k hk
    simp only [mem_Ico] at hk
    have hμ : 0 < mu (Real.pi * k / N) :=
      mu_pos (div_pos (mul_pos Real.pi_pos (by exact_mod_cast hk.1)) (by positivity)) (by
        have hN : (k : ℝ) < N := by exact_mod_cast hk.2
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos])
    have hsh : Real.sinh (mu (Real.pi * k / N) * ((R : ℝ) + 1)) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (by positivity)).ne'
    have hsub : ((R : ℝ) + 1 - ((0 : ℤ) : ℝ)) = (R : ℝ) + 1 := by norm_num
    rw [hsub, div_self hsh, mul_one]
    have ha : ((x + R + 1).toNat : ℝ) = (x : ℝ) + (R : ℝ) + 1 := by
      have hnn : 0 ≤ x + R + 1 := by omega
      have := Int.toNat_of_nonneg hnn
      exact_mod_cast this
    have hb : Real.pi * k * ((R + 1 : ℕ) : ℝ) / N = Real.pi * k / 2 := by
      dsimp [N]; push_cast; field_simp
    rw [ha, hb]; ring_nf
  rw [Finset.sum_congr rfl h1]
  have heq : (1 / ((R : ℝ) + 1)) = (2 / (N : ℝ)) := by dsimp [N]; push_cast; field_simp
  rw [heq]
  have ho := sine_orth (N := N) (a := (x + R + 1).toNat) (b := R + 1)
    (by dsimp [N]; omega) (by dsimp [N]; omega) (by dsimp [N]; omega)
  rw [ho]
  by_cases h : x = 0
  · subst h; simp
  · rw [if_neg h, if_neg (by omega)]

theorem GR_lap {R : ℕ} {p : Pt} (hp : p ∈ box R) :
    lap (GR R) p = if p = (0, 1) then 1 else 0 := by
  rcases p with ⟨x, y⟩
  simp only [box, mem_product, mem_Icc] at hp
  have he := GR_eq_raw_of_pos R (x + 1) y (by omega) (by omega)
  have hw := GR_eq_raw_of_pos R (x - 1) y (by omega) (by omega)
  have hn := GR_eq_raw_of_pos R x (y + 1) (by omega) (by omega)
  have hc := GR_eq_raw_of_pos R x y (by omega) (by omega)
  have hs : GR R (x, y - 1) = GR_raw R x (y - 1) - (if y = 1 ∧ x = 0 then 1 else 0) := by
    by_cases hy1 : y = 1
    · subst hy1
      have hnb : (x, (0 : ℤ)) ∉ box R := by simp [box]
      rw [show (1 : ℤ) - 1 = 0 by omega, GR_off hnb, GR_raw_zero R x (by omega)]
      by_cases hx0 : x = 0 <;> simp [hx0]
    · rw [GR_eq_raw_of_pos R x (y - 1) (by omega) (by omega)]; simp [hy1]
  have hraw : lap (fun q => GR_raw R q.1 q.2) (x, y) = 0 := by
    unfold lap GR_raw
    set c : ℝ := 1 / ((R : ℝ) + 1)
    have hfac : ∀ s1 s2 s3 s4 s5 : ℝ, 4 * (c * s1) - c * s2 - c * s3 - c * s4 - c * s5 =
        c * (4 * s1 - s2 - s3 - s4 - s5) := fun _ _ _ _ _ => by ring
    rw [hfac]
    apply mul_eq_zero_of_right
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro k hk
    set θ : ℝ := Real.pi * k / (2 * R + 2 : ℕ)
    set μ : ℝ := mu θ
    set A : ℝ := θ * ((x : ℝ) + (R : ℝ) + 1)
    set B : ℝ := μ * ((R : ℝ) + 1 - y)
    have hx_trig : Real.sin (θ * (((x + 1 : ℤ) : ℝ) + (R : ℝ) + 1)) +
        Real.sin (θ * (((x - 1 : ℤ) : ℝ) + (R : ℝ) + 1)) = 2 * Real.cos θ * Real.sin A := by
      have h1 : θ * (((x + 1 : ℤ) : ℝ) + (R : ℝ) + 1) = A + θ := by dsimp [A]; push_cast; ring
      have h2 : θ * (((x - 1 : ℤ) : ℝ) + (R : ℝ) + 1) = A - θ := by dsimp [A]; push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    have hy_trig : Real.sinh (μ * ((R : ℝ) + 1 - ((y + 1 : ℤ) : ℝ))) +
        Real.sinh (μ * ((R : ℝ) + 1 - ((y - 1 : ℤ) : ℝ))) = 2 * Real.cosh μ * Real.sinh B := by
      have h1 : μ * ((R : ℝ) + 1 - ((y + 1 : ℤ) : ℝ)) = B - μ := by dsimp [B]; push_cast; ring
      have h2 : μ * ((R : ℝ) + 1 - ((y - 1 : ℤ) : ℝ)) = B + μ := by dsimp [B]; push_cast; ring
      rw [h1, h2, Real.sinh_sub, Real.sinh_add]; ring
    have hcm : Real.cosh μ = 2 - Real.cos θ := cosh_mu θ
    have hcomb :
        4 * (Real.sin A * Real.sin (Real.pi * k / 2) * (Real.sinh B / Real.sinh (μ * ((R : ℝ) + 1)))) -
        Real.sin (θ * (((x + 1 : ℤ) : ℝ) + (R : ℝ) + 1)) * Real.sin (Real.pi * k / 2) * (Real.sinh B / Real.sinh (μ * ((R : ℝ) + 1))) -
        Real.sin (θ * (((x - 1 : ℤ) : ℝ) + (R : ℝ) + 1)) * Real.sin (Real.pi * k / 2) * (Real.sinh B / Real.sinh (μ * ((R : ℝ) + 1))) -
        Real.sin A * Real.sin (Real.pi * k / 2) * (Real.sinh (μ * ((R : ℝ) + 1 - ((y + 1 : ℤ) : ℝ))) / Real.sinh (μ * ((R : ℝ) + 1))) -
        Real.sin A * Real.sin (Real.pi * k / 2) * (Real.sinh (μ * ((R : ℝ) + 1 - ((y - 1 : ℤ) : ℝ))) / Real.sinh (μ * ((R : ℝ) + 1))) = 0 := by
      have hsh := hy_trig
      have hs := hx_trig
      rw [hcm] at hsh
      linear_combination (-(Real.sin (Real.pi * k / 2) * (Real.sinh B / Real.sinh (μ * ((R : ℝ) + 1))))) * hs -
        (Real.sin A * Real.sin (Real.pi * k / 2) / Real.sinh (μ * ((R : ℝ) + 1))) * hsh
    exact hcomb
  unfold lap at hraw ⊢
  rw [hc, he, hw, hn, hs]
  have heq : (if (x, y) = (0, 1) then (1 : ℝ) else 0) = if y = 1 ∧ x = 0 then 1 else 0 := by
    simp [Prod.ext_iff, and_comm]
  rw [heq]
  linarith

/-- Discrete maximum principle on `box R`. -/
theorem box_min_nonneg {R : ℕ} {g : Pt → ℝ}
    (hoff : ∀ p, p ∉ box R → 0 ≤ g p)
    (hlap : ∀ p ∈ box R, 0 ≤ lap g p) :
    ∀ p, 0 ≤ g p := by
  by_contra hbad
  push Not at hbad
  obtain ⟨p0, hp0⟩ := hbad
  have hmem0 : p0 ∈ box R := by by_contra hm; linarith [hoff p0 hm]
  obtain ⟨w, hw, hmin⟩ := exists_min_image (box R) g ⟨p0, hmem0⟩
  have hneg : g w < 0 := (hmin p0 hmem0).trans_lt hp0
  let Q := (box R).filter (fun p => g p = g w)
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := exists_max_image Q (fun p => p.2) ⟨w, mem_filter.mpr ⟨hw, rfl⟩⟩
  have hmb : (x, y) ∈ box R := (mem_filter.mp hxy).1
  have hval : g (x, y) = g w := (mem_filter.mp hxy).2
  have hlo : ∀ q, g w ≤ g q := fun q => by
    by_cases hq : q ∈ box R
    · exact hmin q hq
    · linarith [hoff q hq]
  have hl := hlap (x, y) hmb
  unfold lap at hl
  have ha := hlo (x + 1, y)
  have hb := hlo (x - 1, y)
  have hc := hlo (x, y + 1)
  have hd := hlo (x, y - 1)
  have hup : g (x, y + 1) = g w := by linarith
  have hup_mem : (x, y + 1) ∈ box R := by
    by_contra hn; linarith [hoff (x, y + 1) hn]
  have hgt := hmax (x, y + 1) (mem_filter.mpr ⟨hup_mem, hup⟩)
  omega

theorem GR_nonneg (R : ℕ) (p : Pt) : 0 ≤ GR R p := by
  apply box_min_nonneg
  · intro q hq; rw [GR_off hq]
  · intro q hq; rw [GR_lap hq]; split_ifs <;> norm_num

private lemma GRy_eq_raw_of_mem (R : ℕ) (x y : ℤ) (hx : -(R : ℤ) - 1 ≤ x ∧ x ≤ R + 1)
    (hy : 0 ≤ y ∧ y ≤ R + 1) :
    GRy R (x, y) =
    (2 / ((R : ℝ) + 1)) * ∑ j ∈ Ico 1 (R + 1),
      let φ := Real.pi * j / (R + 1 : ℕ)
      Real.sin (φ * y) * Real.sin φ *
        (Real.sinh (mu φ * (((R : ℝ) + 1) - |x|)) /
          (2 * Real.sinh (mu φ) * Real.cosh (mu φ * ((R : ℝ) + 1)))) := by
  by_cases hm : (x, y) ∈ box R
  · simp [GRy, hm]
  · rw [GRy_off hm]; symm; apply mul_eq_zero_of_right; apply Finset.sum_eq_zero
    intro j _
    simp only [box, mem_product, mem_Icc, not_and_or, not_le] at hm
    rcases hm with (h1 | h2) | (h3 | h4)
    · have hxx : x = -(R : ℤ) - 1 := by omega
      rw [hxx]; push_cast
      have habs : |-((R : ℝ)) - 1| = (R : ℝ) + 1 := by
        rw [abs_of_nonpos (by linarith)]; ring
      simp [habs]
    · have hxx : x = (R : ℤ) + 1 := by omega
      rw [hxx]; push_cast
      have habs : |(R : ℝ) + 1| = (R : ℝ) + 1 := abs_of_nonneg (by linarith)
      simp [habs]
    · have hyy : y = 0 := by omega
      rw [hyy]; push_cast; simp
    · have hyy : y = (R : ℤ) + 1 := by omega
      rw [hyy]
      have harg : Real.pi * j / ((R : ℝ) + 1) * ((R : ℝ) + 1) = (j : ℝ) * Real.pi := by
        field_simp
      dsimp only; push_cast
      rw [harg, Real.sin_nat_mul_pi]; ring

theorem GRy_lap {R : ℕ} {p : Pt} (hp : p ∈ box R) :
    lap (GRy R) p = if p = (0, 1) then 1 else 0 := by
  rcases p with ⟨x, y⟩
  simp only [box, mem_product, mem_Icc] at hp
  have hc := GRy_eq_raw_of_mem R x y (by omega) (by omega)
  have he := GRy_eq_raw_of_mem R (x + 1) y (by omega) (by omega)
  have hw := GRy_eq_raw_of_mem R (x - 1) y (by omega) (by omega)
  have hn := GRy_eq_raw_of_mem R x (y + 1) (by omega) (by omega)
  have hs := GRy_eq_raw_of_mem R x (y - 1) (by omega) (by omega)
  unfold lap
  rw [hc, he, hw, hn, hs]
  set c : ℝ := 2 / ((R : ℝ) + 1)
  have hfac : ∀ s1 s2 s3 s4 s5 : ℝ, 4 * (c * s1) - c * s2 - c * s3 - c * s4 - c * s5 =
      c * (4 * s1 - s2 - s3 - s4 - s5) := fun _ _ _ _ _ => by ring
  rw [hfac, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  by_cases hx0 : x = 0
  · subst hx0
    have hsimp : ∀ j ∈ Ico 1 (R + 1),
        4 * (Real.sin (Real.pi * j / (R + 1 : ℕ) * y) * Real.sin (Real.pi * j / (R + 1 : ℕ)) *
              (Real.sinh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1 - |((0 : ℤ) : ℝ)|)) /
                (2 * Real.sinh (mu (Real.pi * j / (R + 1 : ℕ))) * Real.cosh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1))))) -
        Real.sin (Real.pi * j / (R + 1 : ℕ) * y) * Real.sin (Real.pi * j / (R + 1 : ℕ)) *
              (Real.sinh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1 - |((0 + 1 : ℤ) : ℝ)|)) /
                (2 * Real.sinh (mu (Real.pi * j / (R + 1 : ℕ))) * Real.cosh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1)))) -
        Real.sin (Real.pi * j / (R + 1 : ℕ) * y) * Real.sin (Real.pi * j / (R + 1 : ℕ)) *
              (Real.sinh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1 - |((0 - 1 : ℤ) : ℝ)|)) /
                (2 * Real.sinh (mu (Real.pi * j / (R + 1 : ℕ))) * Real.cosh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1)))) -
        Real.sin (Real.pi * j / (R + 1 : ℕ) * ((y + 1 : ℤ) : ℝ)) * Real.sin (Real.pi * j / (R + 1 : ℕ)) *
              (Real.sinh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1 - |((0 : ℤ) : ℝ)|)) /
                (2 * Real.sinh (mu (Real.pi * j / (R + 1 : ℕ))) * Real.cosh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1)))) -
        Real.sin (Real.pi * j / (R + 1 : ℕ) * ((y - 1 : ℤ) : ℝ)) * Real.sin (Real.pi * j / (R + 1 : ℕ)) *
              (Real.sinh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1 - |((0 : ℤ) : ℝ)|)) /
                (2 * Real.sinh (mu (Real.pi * j / (R + 1 : ℕ))) * Real.cosh (mu (Real.pi * j / (R + 1 : ℕ)) * ((R : ℝ) + 1)))) =
        Real.sin (Real.pi * j * y.toNat / (R + 1 : ℕ)) * Real.sin (Real.pi * j * (1 : ℕ) / (R + 1 : ℕ)) := by
      intro j hj
      simp only [mem_Ico] at hj
      set φ : ℝ := Real.pi * j / (R + 1 : ℕ)
      set ν : ℝ := mu φ
      have hν : 0 < ν := mu_pos (div_pos (mul_pos Real.pi_pos (by exact_mod_cast hj.1)) (by positivity)) (by
        have hlt : (j : ℝ) < (R : ℝ) + 1 := by exact_mod_cast hj.2
        dsimp [φ]; rw [div_lt_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos])
      have hsh_ne : 2 * Real.sinh ν * Real.cosh (ν * ((R : ℝ) + 1)) ≠ 0 := by
        have h1 : 0 < Real.sinh ν := Real.sinh_pos_iff.mpr hν
        have h2 : 0 < Real.cosh (ν * ((R : ℝ) + 1)) := Real.cosh_pos _
        positivity
      have hy_trig : Real.sin (φ * ((y + 1 : ℤ) : ℝ)) + Real.sin (φ * ((y - 1 : ℤ) : ℝ)) =
          2 * Real.cos φ * Real.sin (φ * y) := by
        have e1 : φ * ((y + 1 : ℤ) : ℝ) = φ * y + φ := by push_cast; ring
        have e2 : φ * ((y - 1 : ℤ) : ℝ) = φ * y - φ := by push_cast; ring
        rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
      have h0_id : 2 * Real.cosh ν * Real.sinh (ν * ((R : ℝ) + 1)) -
          2 * Real.sinh (ν * ((R : ℝ) + 1 - 1)) = 2 * Real.sinh ν * Real.cosh (ν * ((R : ℝ) + 1)) := by
        have e : ν * ((R : ℝ) + 1 - 1) = ν * ((R : ℝ) + 1) - ν := by ring
        rw [e, Real.sinh_sub]; ring
      have hcm : Real.cosh ν = 2 - Real.cos φ := cosh_mu φ
      rw [hcm] at h0_id
      have hyt : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hleft : Real.sin (Real.pi * j * (y.toNat : ℝ) / (R + 1 : ℕ)) *
          Real.sin (Real.pi * j * (1 : ℕ) / (R + 1 : ℕ)) = Real.sin (φ * y) * Real.sin φ := by
        dsimp [φ]; rw [hyt]; push_cast; ring_nf
      have ha0 : |((0 : ℤ) : ℝ)| = 0 := by norm_num
      have ha1 : |((0 + 1 : ℤ) : ℝ)| = 1 := by norm_num
      have ham1 : |((0 - 1 : ℤ) : ℝ)| = 1 := by norm_num
      rw [hleft, ha0, ha1, ham1, sub_zero]
      field_simp [hsh_ne]
      have hstep : 4 * Real.sin (φ * y) * Real.sinh (ν * ((R : ℝ) + 1)) -
          Real.sin (φ * y) * Real.sinh (ν * ((R : ℝ) + 1 - 1)) -
          Real.sin (φ * y) * Real.sinh (ν * ((R : ℝ) + 1 - 1)) -
          Real.sin (φ * ((y + 1 : ℤ) : ℝ)) * Real.sinh (ν * ((R : ℝ) + 1)) -
          Real.sin (φ * ((y - 1 : ℤ) : ℝ)) * Real.sinh (ν * ((R : ℝ) + 1)) =
          Real.sin (φ * y) * (2 * Real.sinh ν * Real.cosh (ν * ((R : ℝ) + 1))) := by
        linear_combination -Real.sinh (ν * ((R : ℝ) + 1)) * hy_trig + Real.sin (φ * y) * h0_id
      have hres := congrArg (fun z => Real.sin φ * z) hstep
      linarith
    simp only [Int.cast_abs]
    have hcast : c = 2 / ((R + 1 : ℕ) : ℝ) := by dsimp [c]; push_cast; rfl
    trans (2 / ((R + 1 : ℕ) : ℝ) * ∑ j ∈ Ico 1 (R + 1),
        Real.sin (Real.pi * j * y.toNat / (R + 1 : ℕ)) * Real.sin (Real.pi * j * (1 : ℕ) / (R + 1 : ℕ)))
    · congr 1
      exact Finset.sum_congr rfl hsimp
    rw [sine_orth (N := R + 1) (a := y.toNat) (b := 1) (by omega) (by omega) (by omega)]
    by_cases hy1 : y = 1
    · subst hy1; simp
    · rw [if_neg (by omega), if_neg (by simp [hy1])]
  · rw [if_neg (by simp [hx0])]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro j hj
    set φ : ℝ := Real.pi * j / (R + 1 : ℕ)
    set ν : ℝ := mu φ
    have habs_step : |(x + 1 : ℝ)| = |(x : ℝ)| + 1 ∧ |(x - 1 : ℝ)| = |(x : ℝ)| - 1 ∨
        |(x + 1 : ℝ)| = |(x : ℝ)| - 1 ∧ |(x - 1 : ℝ)| = |(x : ℝ)| + 1 := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · right
        have h1 : (x : ℝ) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
        constructor
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      · left
        have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
        constructor
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hsh_sum : Real.sinh (ν * ((R : ℝ) + 1 - |((x + 1 : ℤ) : ℝ)|)) +
        Real.sinh (ν * ((R : ℝ) + 1 - |((x - 1 : ℤ) : ℝ)|)) =
        2 * Real.cosh ν * Real.sinh (ν * ((R : ℝ) + 1 - |(x : ℝ)|)) := by
      set B : ℝ := ν * ((R : ℝ) + 1 - |(x : ℝ)|)
      rcases habs_step with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have s1 : ν * ((R : ℝ) + 1 - |((x + 1 : ℤ) : ℝ)|) = B - ν := by dsimp [B]; push_cast; rw [e1]; ring
        have s2 : ν * ((R : ℝ) + 1 - |((x - 1 : ℤ) : ℝ)|) = B + ν := by dsimp [B]; push_cast; rw [e2]; ring
        rw [s1, s2, Real.sinh_sub, Real.sinh_add]; ring
      · have s1 : ν * ((R : ℝ) + 1 - |((x + 1 : ℤ) : ℝ)|) = B + ν := by dsimp [B]; push_cast; rw [e1]; ring
        have s2 : ν * ((R : ℝ) + 1 - |((x - 1 : ℤ) : ℝ)|) = B - ν := by dsimp [B]; push_cast; rw [e2]; ring
        rw [s1, s2, Real.sinh_add, Real.sinh_sub]; ring
    have hy_trig : Real.sin (φ * ((y + 1 : ℤ) : ℝ)) + Real.sin (φ * ((y - 1 : ℤ) : ℝ)) =
        2 * Real.cos φ * Real.sin (φ * y) := by
      have e1 : φ * ((y + 1 : ℤ) : ℝ) = φ * y + φ := by push_cast; ring
      have e2 : φ * ((y - 1 : ℤ) : ℝ) = φ * y - φ := by push_cast; ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
    have hcm : Real.cosh ν = 2 - Real.cos φ := cosh_mu φ
    rw [hcm] at hsh_sum
    dsimp only
    simp only [Int.cast_abs]
    dsimp only [ν] at hsh_sum ⊢
    linear_combination -(Real.sin (φ * y) * Real.sin φ / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * ((R : ℝ) + 1)))) * hsh_sum -
      (Real.sin φ * (Real.sinh (mu φ * ((R : ℝ) + 1 - |(x : ℝ)|)) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * ((R : ℝ) + 1))))) * hy_trig

theorem GR_eq_GRy (R : ℕ) (p : Pt) : GR R p = GRy R p := by
  have h1 : ∀ q, 0 ≤ GR R q - GRy R q := by
    apply box_min_nonneg
    · intro q hq; rw [GR_off hq, GRy_off hq, sub_self]
    · intro q hq
      have : lap (fun v => GR R v - GRy R v) q = lap (GR R) q - lap (GRy R) q := by unfold lap; ring
      rw [this, GR_lap hq, GRy_lap hq, sub_self]
  have h2 : ∀ q, 0 ≤ GRy R q - GR R q := by
    apply box_min_nonneg
    · intro q hq; rw [GR_off hq, GRy_off hq, sub_self]
    · intro q hq
      have : lap (fun v => GRy R v - GR R v) q = lap (GRy R) q - lap (GR R) q := by unfold lap; ring
      rw [this, GR_lap hq, GRy_lap hq, sub_self]
  linarith [h1 p, h2 p]

theorem GR_symm_x (R : ℕ) (x y : ℤ) : GR R (-x, y) = GR R (x, y) := by
  rw [GR_eq_GRy, GR_eq_GRy]
  have hmem : (-x, y) ∈ box R ↔ (x, y) ∈ box R := by simp [box]; omega
  by_cases hm : (x, y) ∈ box R
  · simp [GRy, hm, hmem.mpr hm]
  · simp [GRy, hm, mt hmem.mp hm]

end RotorLog
end
