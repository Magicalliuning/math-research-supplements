import Mathlib

/-!
# Explicit discrete Dirichlet Green's function on half-plane rectangles

For `R : ℕ`, define the symmetric box `box R = Icc (-R : ℤ) R ×ˢ Icc 1 R`.
Using finite discrete sine-sinh expansions in `x` and `y`, we construct the
exact discrete Dirichlet Green's function `GR R` with pole at `(0, 1)` and prove:
- Exact vanishing outside `box R` and exact discrete Poisson equation on `box R`.
- Nonnegativity and symmetry in `x`.
- Uniform decay: `0 ≤ GR R (x, y) ≤ 2 * π / max |x| y`.
- Sharp outer boundary (harmonic measure) bounds:
  `GR R (x, R) ≤ C_top / (R + 1)^2` and `GR R (R, y) ≤ C_side * y / (R + 1)^3`.
- Caccioppoli-based `L¹` gradient bound:
  `∑ e ∈ edges (R+1), |rgrad (GR R) e| ≤ C_grad * log (R + 2)`.
- Comparison with the infinite half-plane Green's function `Ginf`:
  `|Ginf (0, 1) - GR R (0, 1)| ≤ C_bdry / (R + 1)^2`, where `Ginf (0, 1) = q 0`.

All constants are explicit and completely independent of `R`.
-/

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
        dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hz, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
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
          push_cast; field_simp [hN0]; ring
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      simp [hz1, if_pos (dvd_mul_right _ _)]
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
          push_cast; field_simp [hN0]; ring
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
          Real.cos (Real.pi * m * 0 / N) + ∑ k ∈ Ico 1 N, Real.cos (Real.pi * m * k / N) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hB : ∑ k ∈ Ico N (2 * N), Real.cos (Real.pi * m * k / N) =
          Real.cos (Real.pi * m * N / N) + ∑ k ∈ Ico (N + 1) (2 * N), Real.cos (Real.pi * m * k / N) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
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
          rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hN0]; ring
        rw [harg, ← Real.cos_neg, neg_sub, Real.cos_sub_int_mul_two_pi]
    have h0 : Real.cos (Real.pi * m * (0 : ℕ) / N) = 1 := by simp
    have hN' : Real.cos (Real.pi * m * (N : ℕ) / N) = Real.cos (Real.pi * m) := by
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      congr 1; field_simp [hN0]
    rw [hsplit, h0, hN', hsym]; ring
  have hprod : ∀ k : ℕ,
      Real.sin (Real.pi * k * a / N) * Real.sin (Real.pi * k * b / N) =
      (Real.cos (Real.pi * ((a : ℤ) - b) * k / N) -
       Real.cos (Real.pi * ((a : ℤ) + b) * k / N)) / 2 := by
    intro k
    rw [Real.cos_sub_cos]
    push_cast
    ring_nf
    simp [mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg]
  have hdiff_cos : Real.cos (Real.pi * ((a : ℤ) - b)) = Real.cos (Real.pi * ((a : ℤ) + b)) := by
    have heq : Real.pi * ((a : ℤ) + b) = Real.pi * ((a : ℤ) - b) + (b : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  simp_rw [hprod, ← Finset.sum_div, Finset.sum_sub_distrib, heven]
  rw [hdiff_cos, hcos ((a : ℤ) - b), hcos ((a : ℤ) + b)]
  have hndvd_add : ¬ (2 * N : ℤ) ∣ ((a : ℤ) + b) := by
    rintro ⟨q, hq⟩; omega
  rw [if_neg hndvd_add]
  by_cases hab : a = b
  · subst hab
    have hd : (2 * N : ℤ) ∣ ((a : ℤ) - a) := by simp
    rw [if_pos hd, if_pos rfl]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp [hN0]; ring
  · have hnd : ¬ (2 * N : ℤ) ∣ ((a : ℤ) - b) := by
      rintro ⟨q, hq⟩; omega
    rw [if_neg hnd, if_neg hab]
    ring

/-- The decay rate `μ(θ) > 0` satisfying `cosh μ = 2 - cos θ`, i.e., `sinh(μ/2) = sin(θ/2)`. -/
def mu (θ : ℝ) : ℝ := 2 * Real.arsinh (Real.sin (θ / 2))

lemma mu_pos {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Real.pi) : 0 < mu θ := by
  unfold mu
  have : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h0 : 0 < Real.arsinh (Real.sin (θ / 2)) := by
    rw [← Real.arsinh_zero]
    exact Real.arsinh_strictMono this
  linarith

lemma cosh_mu (θ : ℝ) : Real.cosh (mu θ) = 2 - Real.cos θ := by
  unfold mu
  have h1 : Real.cosh (2 * Real.arsinh (Real.sin (θ / 2))) =
      1 + 2 * (Real.sinh (Real.arsinh (Real.sin (θ / 2)))) ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq']
    ring
  rw [h1, Real.sinh_arsinh]
  have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    rw [this, Real.cos_sq']
    ring
  linarith

lemma mu_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) : θ / Real.pi ≤ mu θ := by
  have hs : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (show θ / 2 ≤ Real.pi / 2 by linarith)
    linarith
  have hsin_le : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one _
  have hars_le : Real.arsinh (Real.sin (θ / 2)) ≤ 1 := by
    rw [← Real.arsinh_sinh 1]
    apply Real.arsinh_strictMono.monotone
    have hsinh1 : (1 : ℝ) ≤ Real.sinh 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h2 := Real.exp_neg_one_lt_one_div_two
      rw [Real.sinh_eq]; linarith
    linarith
  have hsinh_le_two : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.sinh u ≤ 2 * u := by
    intro u hu0 hu1
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t => 2 * t - Real.sinh t) (2 - Real.cosh x) x := by
      intro x _
      exact ((hasDerivAt_id x).const_mul 2).sub (Real.hasDerivAt_sinh x)
    have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 - Real.cosh x := by
      intro x ⟨hx0, hx1⟩
      have hc : Real.cosh x ≤ Real.cosh 1 := by
        rw [Real.cosh_eq, Real.cosh_eq]
        have h1e : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
        have h2e : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith [Real.exp_le_exp.mpr hx1, Real.exp_pos (-1 : ℝ)]
      have hc1 : Real.cosh 1 ≤ 2 := by
        rw [Real.cosh_eq]
        have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hm1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith
      linarith
    have hmono : MonotoneOn (fun t => 2 * t - Real.sinh t) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun x _ => (hderiv x ⟨by norm_num, by norm_num⟩).differentiableAt.continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x (interior_subset hx)).deriv]
          exact hnonneg x (interior_subset hx))
    have h0' := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    simp only [mul_zero, Real.sinh_zero, sub_zero] at h0'
    linarith
  have hars_nn : 0 ≤ Real.arsinh (Real.sin (θ / 2)) := by
    rw [← Real.arsinh_zero]
    exact Real.arsinh_strictMono.monotone (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hstep := hsinh_le_two _ hars_nn hars_le
  rw [Real.sinh_arsinh] at hstep
  unfold mu
  linarith

lemma sinh_sub_le_exp_mul {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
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
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t => 1 - Real.exp (-t) - t / 2) (Real.exp (-x) - 1 / 2) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).neg.exp).const_sub 1
    have h2 := (hasDerivAt_id x).div_const 2
    simpa [mul_comm] using h1.sub h2
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.exp (-x) - 1 / 2 := by
    intro x ⟨_, hx1⟩
    have h1 : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 2 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      have : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    linarith
  have hmono : MonotoneOn (fun t => 1 - Real.exp (-t) - t / 2) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (by fun_prop)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x (interior_subset hx)).deriv]
        exact hnonneg x (interior_subset hx))
  have h0' := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [neg_zero, Real.exp_zero, sub_self, zero_div] at h0'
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
    rw [geom_sum_eq hlt.ne]
    rw [div_le_div_iff_of_pos_right (by linarith)]
    · linarith [pow_nonneg (Real.exp_pos (-α)).le N]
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
      rw [hxx]; push_cast; simp
    · have hxx : x = (R : ℤ) + 1 := by omega
      rw [hxx]
      have harg : Real.pi * k / ((2 * R + 2 : ℕ) : ℝ) * (((R + 1 : ℤ) : ℝ) + (R : ℝ) + 1) =
          (k : ℝ) * Real.pi := by
        push_cast; field_simp; ring
      simp [harg, Real.sin_nat_mul_pi]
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
      mu_pos (by positivity) (by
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
      dsimp [N]; push_cast; field_simp; ring
    rw [ha, hb]; ring_nf
  rw [Finset.sum_congr rfl h1]
  have heq : (1 / ((R : ℝ) + 1)) = (2 / (N : ℝ)) := by dsimp [N]; push_cast; field_simp; ring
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
    simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply mul_eq_zero_of_right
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
  push_neg at hbad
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
      have harg : Real.pi * j / ((R + 1 : ℕ) : ℝ) * (((R + 1 : ℤ) : ℝ)) = (j : ℝ) * Real.pi := by
        push_cast; field_simp; ring
      simp [harg, Real.sin_nat_mul_pi]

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
  simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  by_cases hx0 : x = 0
  · subst hx0
    have hsimp : ∀ j ∈ Ico 1 (R + 1),
        let φ := Real.pi * j / (R + 1 : ℕ)
        4 * (Real.sin (φ * y) * Real.sin φ *
              (Real.sinh (mu φ * ((R : ℝ) + 1 - |(0 : ℝ)|)) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * ((R : ℝ) + 1))))) -
        Real.sin (φ * y) * Real.sin φ *
              (Real.sinh (mu φ * ((R : ℝ) + 1 - |(1 : ℝ)|)) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * ((R : ℝ) + 1)))) -
        Real.sin (φ * y) * Real.sin φ *
              (Real.sinh (mu φ * ((R : ℝ) + 1 - |(-1 : ℝ)|)) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * ((R : ℝ) + 1)))) -
        Real.sin (φ * ((y : ℝ) + 1)) * Real.sin φ *
              (Real.sinh (mu φ * ((R : ℝ) + 1 - |(0 : ℝ)|)) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * ((R : ℝ) + 1)))) -
        Real.sin (φ * ((y : ℝ) - 1)) * Real.sin φ *
              (Real.sinh (mu φ * ((R : ℝ) + 1 - |(0 : ℝ)|)) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * ((R : ℝ) + 1)))) =
        Real.sin (Real.pi * j * y.toNat / (R + 1 : ℕ)) * Real.sin (Real.pi * j * (1 : ℕ) / (R + 1 : ℕ)) := by
      intro j hj
      simp only [mem_Ico] at hj
      set φ : ℝ := Real.pi * j / (R + 1 : ℕ)
      set ν : ℝ := mu φ
      have hν : 0 < ν := mu_pos (by positivity) (by
        have : (j : ℝ) < R + 1 := by exact_mod_cast hj.2
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
      have hsh_ne : 2 * Real.sinh ν * Real.cosh (ν * ((R : ℝ) + 1)) ≠ 0 := by
        have h1 : 0 < Real.sinh ν := Real.sinh_pos_iff.mpr hν
        have h2 : 0 < Real.cosh (ν * ((R : ℝ) + 1)) := Real.cosh_pos _
        positivity
      have hy_trig : Real.sin (φ * (y + 1)) + Real.sin (φ * (y - 1)) = 2 * Real.cos φ * Real.sin (φ * y) := by
        have e1 : φ * (y + 1) = φ * y + φ := by ring
        have e2 : φ * (y - 1) = φ * y - φ := by ring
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
      rw [hleft, abs_zero, abs_one, abs_neg, abs_one, sub_zero]
      field_simp [hsh_ne]
      linear_combination -(Real.sin (φ * y) * Real.sin φ * Real.sinh (ν * ((R : ℝ) + 1))) * hy_trig +
        (Real.sin (φ * y) * Real.sin φ) * h0_id
    have hcongr := Finset.sum_congr rfl (fun j hj => by simpa only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_one, zero_add, zero_sub] using hsimp j hj)
    rw [hcongr]
    have hcast : (2 / ((R : ℝ) + 1)) = 2 / ((R + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, sine_orth (N := R + 1) (a := y.toNat) (b := 1) (by omega) (by omega) (by omega)]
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
        constructor <;> (rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring)
      · left
        have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
        constructor <;> (rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring)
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
    linear_combination -(Real.sin (φ * y) * Real.sin φ / (2 * Real.sinh ν * Real.cosh (ν * ((R : ℝ) + 1)))) * hsh_sum -
      (Real.sin φ * (Real.sinh (ν * ((R : ℝ) + 1 - |(x : ℝ)|)) / (2 * Real.sinh ν * Real.cosh (ν * ((R : ℝ) + 1))))) * hy_trig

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

/-- Decay in height: `0 ≤ GR R (x, y) ≤ 4 / y`. -/
theorem GR_le_y {R : ℕ} {x y : ℤ} (hy : 1 ≤ y) : GR R (x, y) ≤ 4 / (y : ℝ) := by
  by_cases hm : (x, y) ∈ box R
  · simp only [box, mem_product, mem_Icc] at hm
    have habs : GR R (x, y) ≤ |GR R (x, y)| := le_abs_self _
    refine habs.trans ?_
    simp only [GR, show (x, y) ∈ box R by simp [box, hm], if_true]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((R : ℝ) + 1))]
    have hsum : |∑ k ∈ Ico 1 (2 * R + 2),
        let θ := Real.pi * k / (2 * R + 2 : ℕ)
        Real.sin (θ * (x + (R : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
          (Real.sinh (mu θ * ((R : ℝ) + 1 - y)) / Real.sinh (mu θ * ((R : ℝ) + 1)))| ≤
        ∑ k ∈ Ico 1 (2 * R + 2), Real.exp (-(y : ℝ) / (2 * R + 2) * k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      simp only [mem_Ico] at hk
      set θ : ℝ := Real.pi * k / (2 * R + 2 : ℕ)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ Real.pi := by
        have : (k : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hk.2.le
        dsimp [θ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos]
      have hμ_ge : (k : ℝ) / (2 * R + 2) ≤ mu θ := by
        have := mu_ge hθ0 hθ1
        have heq : θ / Real.pi = (k : ℝ) / (2 * R + 2) := by
          dsimp [θ]; push_cast; field_simp [Real.pi_ne_zero]; ring
        linarith
      have hμ_pos : 0 < mu θ := lt_of_lt_of_le (by positivity) hμ_ge
      have hsh_pos : 0 < Real.sinh (mu θ * ((R : ℝ) + 1)) := Real.sinh_pos_iff.mpr (by positivity)
      have hsh_nn : 0 ≤ Real.sinh (mu θ * ((R : ℝ) + 1 - y)) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hμ_pos.le (by
          have : (y : ℝ) ≤ R := by exact_mod_cast hm.2.2
          linarith))
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hsh_nn hsh_pos.le)]
      have hs1 : |Real.sin (θ * (x + (R : ℝ) + 1))| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin (Real.pi * k / 2)| ≤ 1 := Real.abs_sin_le_one _
      have hfrac : Real.sinh (mu θ * ((R : ℝ) + 1 - y)) / Real.sinh (mu θ * ((R : ℝ) + 1)) ≤
          Real.exp (-mu θ * y) := by
        rw [div_le_iff₀ hsh_pos]
        have := sinh_sub_le_exp_mul (a := mu θ * ((R : ℝ) + 1)) (b := mu θ * y)
          (by positivity) (by
            have : (y : ℝ) ≤ R := by exact_mod_cast hm.2.2
            nlinarith)
        convert this using 1 <;> ring_nf
      have hexp : Real.exp (-mu θ * y) ≤ Real.exp (-(y : ℝ) / (2 * R + 2) * k) := by
        apply Real.exp_le_exp.mpr
        have : (y : ℝ) ≥ 1 := by exact_mod_cast hy
        nlinarith
      nlinarith [mul_nonneg (abs_nonneg (Real.sin (θ * (x + (R : ℝ) + 1)))) (abs_nonneg (Real.sin (Real.pi * k / 2)))]
    have hα0 : 0 < (y : ℝ) / (2 * R + 2) := by positivity
    have hα1 : (y : ℝ) / (2 * R + 2) ≤ 1 := by
      have : (y : ℝ) ≤ R := by exact_mod_cast hm.2.2
      rw [div_le_iff₀ (by positivity)]; linarith
    have hg := geom_exp_bound hα0 hα1 (2 * R + 2)
    calc (1 / ((R : ℝ) + 1)) * _
        ≤ (1 / ((R : ℝ) + 1)) * (2 / ((y : ℝ) / (2 * R + 2))) :=
          mul_le_mul_of_nonneg_left (hsum.trans hg) (by positivity)
      _ = 4 / (y : ℝ) := by
          have hy0 : (y : ℝ) ≠ 0 := by positivity
          have hR0 : (R : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hy0, hR0]; ring
  · rw [GR_off hm]; positivity

/-- Decay in horizontal coordinate: `0 ≤ GR R (x, y) ≤ 2 * π / |x|`. -/
theorem GR_le_x {R : ℕ} {x y : ℤ} (hx : x ≠ 0) : GR R (x, y) ≤ 2 * Real.pi / |(x : ℝ)| := by
  by_cases hm : (x, y) ∈ box R
  · rw [GR_eq_GRy]
    simp only [box, mem_product, mem_Icc] at hm
    refine (le_abs_self _).trans ?_
    simp only [GRy, show (x, y) ∈ box R by simp [box, hm], if_true]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((R + 1 : ℕ) : ℝ))]
    have hxpos : 1 ≤ |(x : ℝ)| := by exact_mod_cast (Int.one_le_abs hx)
    have hxr : |(x : ℝ)| ≤ (R : ℝ) := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : -(R : ℤ) ≤ x ∧ x ≤ R)
    have hsum : |∑ j ∈ Ico 1 (R + 1),
        let φ := Real.pi * j / (R + 1 : ℕ)
        Real.sin (φ * y) * Real.sin φ *
          (Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |x|)) /
            (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))))| ≤
        ∑ j ∈ Ico 1 (R + 1), (Real.pi / 2) * Real.exp (-|(x : ℝ)| / ((R : ℝ) + 1) * j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      simp only [mem_Ico] at hj
      set φ : ℝ := Real.pi * j / (R + 1 : ℕ)
      have hφ0 : 0 ≤ φ := by positivity
      have hφ1 : φ ≤ Real.pi := by
        have : (j : ℝ) ≤ R + 1 := by exact_mod_cast hj.2.le
        dsimp [φ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos]
      have hμ_ge : (j : ℝ) / ((R : ℝ) + 1) ≤ mu φ := by
        have := mu_ge hφ0 hφ1
        have heq : φ / Real.pi = (j : ℝ) / ((R : ℝ) + 1) := by
          dsimp [φ]; push_cast; field_simp [Real.pi_ne_zero]; ring
        linarith
      have hμ_pos : 0 < mu φ := lt_of_lt_of_le (by positivity) hμ_ge
      have hsh_ν : (j : ℝ) / ((R : ℝ) + 1) ≤ Real.sinh (mu φ) :=
        hμ_ge.trans (Real.self_le_sinh (mu φ))
      have hsh_pos : 0 < Real.sinh (mu φ) := lt_of_lt_of_le (by positivity) hsh_ν
      have hch_pos : 0 < Real.cosh (mu φ * (R + 1 : ℕ)) := Real.cosh_pos _
      have hsh_num_nn : 0 ≤ Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |x|)) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hμ_pos.le (by push_cast; linarith))
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hsh_num_nn (by positivity))]
      have hs1 : |Real.sin (φ * y)| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin φ| ≤ φ := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hφ0)
      have hsh_le_ch : Real.sinh (mu φ * ((R + 1 : ℕ) : ℝ)) ≤ Real.cosh (mu φ * ((R + 1 : ℕ) : ℝ)) := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(mu φ * ((R + 1 : ℕ) : ℝ)))]
      have hfrac : Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |x|)) /
          (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))) ≤
          Real.exp (-mu φ * |x|) / (2 * Real.sinh (mu φ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep := sinh_sub_le_exp_mul (a := mu φ * ((R + 1 : ℕ) : ℝ)) (b := mu φ * |x|)
          (by positivity) (by push_cast; nlinarith)
        have h1 : Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |x|)) ≤
            Real.exp (-mu φ * |x|) * Real.cosh (mu φ * ((R + 1 : ℕ) : ℝ)) := by
          have : mu φ * (((R + 1 : ℕ) : ℝ) - |x|) = mu φ * ((R + 1 : ℕ) : ℝ) - mu φ * |x| := by ring
          rw [this]
          calc _ ≤ Real.exp (-(mu φ * |x|)) * Real.sinh (mu φ * ((R + 1 : ℕ) : ℝ)) := hstep
            _ ≤ Real.exp (-(mu φ * |x|)) * Real.cosh (mu φ * ((R + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hsh_le_ch (Real.exp_pos _).le
            _ = _ := by ring_nf
        nlinarith
      have hratio : φ / (2 * Real.sinh (mu φ)) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hφ_eq : φ = Real.pi * ((j : ℝ) / ((R : ℝ) + 1)) := by dsimp [φ]; push_cast; ring
        rw [hφ_eq]; nlinarith [Real.pi_pos]
      have hexp : Real.exp (-mu φ * |x|) ≤ Real.exp (-|(x : ℝ)| / ((R : ℝ) + 1) * j) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc |Real.sin (φ * y)| * |Real.sin φ| *
            (Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |x|)) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))))
          ≤ 1 * φ * (Real.exp (-mu φ * |x|) / (2 * Real.sinh (mu φ))) := by
            apply mul_le_mul (mul_le_mul hs1 hs2 (abs_nonneg _) (by norm_num)) hfrac
              (div_nonneg hsh_num_nn (by positivity)) (by linarith)
        _ = (φ / (2 * Real.sinh (mu φ))) * Real.exp (-mu φ * |x|) := by ring
        _ ≤ (Real.pi / 2) * Real.exp (-|(x : ℝ)| / ((R : ℝ) + 1) * j) :=
            mul_le_mul hratio hexp (Real.exp_pos _).le (by positivity)
    rw [← Finset.mul_sum] at hsum
    have hα0 : 0 < |(x : ℝ)| / ((R : ℝ) + 1) := by positivity
    have hα1 : |(x : ℝ)| / ((R : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hg := geom_exp_bound hα0 hα1 (R + 1)
    calc (2 / ((R + 1 : ℕ) : ℝ)) * _
        ≤ (2 / ((R + 1 : ℕ) : ℝ)) * ((Real.pi / 2) * (2 / (|(x : ℝ)| / ((R : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))) (by positivity)
      _ = 2 * Real.pi / |(x : ℝ)| := by
          push_cast
          have hx0 : |(x : ℝ)| ≠ 0 := by positivity
          have hR0 : (R : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hx0, hR0]
  · rw [GR_off hm]; positivity

/-- Combined uniform inverse-distance decay on the entire half-plane. -/
theorem GR_decay {R : ℕ} {x y : ℤ} (hy : 1 ≤ y) :
    0 ≤ GR R (x, y) ∧ GR R (x, y) ≤ 2 * Real.pi / max |(x : ℝ)| (y : ℝ) := by
  refine ⟨GR_nonneg R (x, y), ?_⟩
  by_cases h : |(x : ℝ)| ≤ (y : ℝ)
  · rw [max_eq_right h]
    exact (GR_le_y hy).trans (div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity))
  · push_neg at h
    rw [max_eq_left h.le]
    have hx : x ≠ 0 := by intro hz; subst hz; simp at h; have : (1 : ℝ) ≤ y := by exact_mod_cast hy; linarith
    exact GR_le_x hx

/-- Elementary bound `k * exp(-k/2) ≤ 4 * exp(-k/4)` and `k^2 * exp(-k) ≤ 16 * exp(-k/2)`. -/
private lemma mul_exp_bound {k : ℕ} :
    (k : ℝ) * Real.exp (-(k : ℝ) / 2) ≤ 4 * Real.exp (-(k : ℝ) / 4) ∧
    (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) ≤ 16 * Real.exp (-(k : ℝ) / 2) := by
  have h1 : (k : ℝ) / 4 ≤ Real.exp ((k : ℝ) / 4) := by
    linarith [Real.add_one_le_exp ((k : ℝ) / 4)]
  have ha : (k : ℝ) * Real.exp (-(k : ℝ) / 2) ≤ 4 * Real.exp (-(k : ℝ) / 4) := by
    have heq : Real.exp ((k : ℝ) / 4) * Real.exp (-(k : ℝ) / 2) = Real.exp (-(k : ℝ) / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(k : ℝ) / 2)).le
    linarith
  refine ⟨ha, ?_⟩
  have hb := sq_le_sq' (by positivity : -(4 * Real.exp (-(k : ℝ) / 4)) ≤ (k : ℝ) * Real.exp (-(k : ℝ) / 2)) ha
  have heq1 : ((k : ℝ) * Real.exp (-(k : ℝ) / 2)) ^ 2 = (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have heq2 : (4 * Real.exp (-(k : ℝ) / 4)) ^ 2 = 16 * Real.exp (-(k : ℝ) / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num; congr 2; ring
  linarith

/-- Exact identity `sinh(mu θ) ≤ 2 * θ` for `0 ≤ θ ≤ π`. -/
private lemma sinh_mu_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    Real.sinh (mu θ) ≤ 2 * θ := by
  have hs : Real.sinh (mu θ / 2) = Real.sin (θ / 2) := by
    unfold mu; rw [show 2 * Real.arsinh (Real.sin (θ / 2)) / 2 = Real.arsinh (Real.sin (θ / 2)) by ring,
      Real.sinh_arsinh]
  have hs_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  have hch_le : Real.cosh (mu θ / 2) ≤ 2 := by
    have hsq : Real.cosh (mu θ / 2) ^ 2 = 1 + Real.sinh (mu θ / 2) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (mu θ / 2); linarith
    rw [hs] at hsq
    have h1' : Real.sin (θ / 2) ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one (θ / 2)]
    nlinarith [Real.cosh_pos (mu θ / 2)]
  have h2 : Real.sinh (mu θ) = 2 * Real.sinh (mu θ / 2) * Real.cosh (mu θ / 2) := by
    rw [show mu θ = 2 * (mu θ / 2) by ring, Real.sinh_two_mul]
  rw [h2, hs]
  nlinarith

/-- Top wall harmonic measure bound: `0 ≤ GR R (x, R) ≤ 512 / (R + 1)^2`. -/
theorem GR_top_le {R : ℕ} (hR : 1 ≤ R) (x : ℤ) :
    GR R (x, R) ≤ 512 / ((R : ℝ) + 1) ^ 2 := by
  by_cases hm : (x, (R : ℤ)) ∈ box R
  · refine (le_abs_self _).trans ?_
    simp only [GR, hm, if_true]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((R : ℝ) + 1))]
    have hsum : |∑ k ∈ Ico 1 (2 * R + 2),
        let θ := Real.pi * k / (2 * R + 2 : ℕ)
        Real.sin (θ * (x + (R : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
          (Real.sinh (mu θ * ((R : ℝ) + 1 - R)) / Real.sinh (mu θ * ((R : ℝ) + 1)))| ≤
        ∑ k ∈ Ico 1 (2 * R + 2), (64 / ((R : ℝ) + 1)) * Real.exp (-(1 / 4 : ℝ) * k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      simp only [mem_Ico] at hk
      set θ : ℝ := Real.pi * k / (2 * R + 2 : ℕ)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ Real.pi := by
        have : (k : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hk.2.le
        dsimp [θ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos]
      have hμ_ge : (k : ℝ) / (2 * R + 2) ≤ mu θ := by
        have := mu_ge hθ0 hθ1
        have heq : θ / Real.pi = (k : ℝ) / (2 * R + 2) := by
          dsimp [θ]; push_cast; field_simp [Real.pi_ne_zero]; ring
        linarith
      have hμ_pos : 0 < mu θ := lt_of_lt_of_le (by positivity) hμ_ge
      have hsh_pos : 0 < Real.sinh (mu θ * ((R : ℝ) + 1)) := Real.sinh_pos_iff.mpr (by positivity)
      have hsub1 : (R : ℝ) + 1 - (R : ℤ) = 1 := by push_cast; ring
      rw [hsub1, mul_one, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Real.sinh_pos_iff.mpr hμ_pos).le hsh_pos.le)]
      have hs1 : |Real.sin (θ * (x + (R : ℝ) + 1))| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin (Real.pi * k / 2)| ≤ 1 := Real.abs_sin_le_one _
      have hsh_lo : Real.exp (mu θ * ((R : ℝ) + 1)) / 4 ≤ Real.sinh (mu θ * ((R : ℝ) + 1)) := by
        have hx : (1 / 2 : ℝ) ≤ mu θ * ((R : ℝ) + 1) := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
          nlinarith
        rw [Real.sinh_eq]
        have he : Real.exp (-(mu θ * ((R : ℝ) + 1))) ≤ Real.exp (-1) * Real.exp (mu θ * ((R : ℝ) + 1)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have he1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
        nlinarith [Real.exp_pos (mu θ * ((R : ℝ) + 1))]
      have hsh_hi : Real.sinh (mu θ) ≤ 2 * θ := sinh_mu_le hθ0 hθ1
      have hfrac : Real.sinh (mu θ) / Real.sinh (mu θ * ((R : ℝ) + 1)) ≤
          (8 * θ) * Real.exp (-(k : ℝ) / 2) := by
        calc Real.sinh (mu θ) / Real.sinh (mu θ * ((R : ℝ) + 1))
            ≤ (2 * θ) / (Real.exp (mu θ * ((R : ℝ) + 1)) / 4) :=
              div_le_div₀ (by positivity) hsh_hi (by positivity) hsh_lo
          _ = (8 * θ) * Real.exp (-(mu θ * ((R : ℝ) + 1))) := by
              rw [Real.exp_neg]; field_simp; ring
          _ ≤ (8 * θ) * Real.exp (-(k : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
      have hθ_hi : θ ≤ 2 * (k : ℝ) / ((R : ℝ) + 1) := by
        dsimp [θ]; push_cast
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hR0 : 0 < (R : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ (by linarith) hR0]; nlinarith
      have hke := (mul_exp_bound (k := k)).1
      calc |Real.sin (θ * (x + (R : ℝ) + 1))| * |Real.sin (Real.pi * k / 2)| *
            (Real.sinh (mu θ) / Real.sinh (mu θ * ((R : ℝ) + 1)))
          ≤ 1 * 1 * ((8 * θ) * Real.exp (-(k : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul hs1 hs2 (abs_nonneg _) (by norm_num)) hfrac (by positivity) (by norm_num)
        _ ≤ 8 * (2 * (k : ℝ) / ((R : ℝ) + 1)) * Real.exp (-(k : ℝ) / 2) := by
            have := mul_le_mul_of_nonneg_right hθ_hi (Real.exp_pos (-(k : ℝ) / 2)).le; linarith
        _ = (16 / ((R : ℝ) + 1)) * ((k : ℝ) * Real.exp (-(k : ℝ) / 2)) := by ring
        _ ≤ (16 / ((R : ℝ) + 1)) * (4 * Real.exp (-(k : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hke (by positivity)
        _ = (64 / ((R : ℝ) + 1)) * Real.exp (-(1 / 4 : ℝ) * k) := by ring_nf
    rw [← Finset.mul_sum] at hsum
    have hg := geom_exp_bound (α := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (2 * R + 2)
    have hsum' : _ ≤ (512 / ((R : ℝ) + 1)) := by
      calc _ ≤ (64 / ((R : ℝ) + 1)) * (2 / (1 / 4 : ℝ)) :=
            hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))
        _ = 512 / ((R : ℝ) + 1) := by ring
    calc (1 / ((R : ℝ) + 1)) * _
        ≤ (1 / ((R : ℝ) + 1)) * (512 / ((R : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum' (by positivity)
      _ = 512 / ((R : ℝ) + 1) ^ 2 := by ring
  · rw [GR_off hm]; positivity

/-- Side wall harmonic measure bound: `0 ≤ GR R (±R, y) ≤ 2048 * y / (R + 1)^3`. -/
theorem GR_side_le {R : ℕ} (hR : 1 ≤ R) {y : ℤ} (hy : 1 ≤ y) :
    GR R (R, y) ≤ 2048 * (y : ℝ) / ((R : ℝ) + 1) ^ 3 := by
  by_cases hm : ((R : ℤ), y) ∈ box R
  · rw [GR_eq_GRy]
    simp only [box, mem_product, mem_Icc] at hm
    refine (le_abs_self _).trans ?_
    simp only [GRy, show ((R : ℤ), y) ∈ box R by simp [box, hm], if_true]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((R + 1 : ℕ) : ℝ))]
    have hsum : |∑ j ∈ Ico 1 (R + 1),
        let φ := Real.pi * j / (R + 1 : ℕ)
        Real.sin (φ * y) * Real.sin φ *
          (Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |(R : ℝ)|)) /
            (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))))| ≤
        ∑ j ∈ Ico 1 (R + 1), (256 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * Real.exp (-(1 / 2 : ℝ) * j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      simp only [mem_Ico] at hj
      set φ : ℝ := Real.pi * j / (R + 1 : ℕ)
      have hφ0 : 0 ≤ φ := by positivity
      have hφ1 : φ ≤ Real.pi := by
        have : (j : ℝ) ≤ R + 1 := by exact_mod_cast hj.2.le
        dsimp [φ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos]
      have hμ_ge : (j : ℝ) / ((R : ℝ) + 1) ≤ mu φ := by
        have := mu_ge hφ0 hφ1
        have heq : φ / Real.pi = (j : ℝ) / ((R : ℝ) + 1) := by
          dsimp [φ]; push_cast; field_simp [Real.pi_ne_zero]; ring
        linarith
      have hμ_pos : 0 < mu φ := lt_of_lt_of_le (by positivity) hμ_ge
      have hsh_pos : 0 < Real.sinh (mu φ) := Real.sinh_pos_iff.mpr hμ_pos
      have hch_pos : 0 < Real.cosh (mu φ * (R + 1 : ℕ)) := Real.cosh_pos _
      have habsR : ((R + 1 : ℕ) : ℝ) - |(R : ℝ)| = 1 := by
        rw [abs_of_nonneg (Nat.cast_nonneg R)]; push_cast; ring
      rw [habsR, mul_one, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hsh_pos.le (by positivity))]
      have hsimp : Real.sinh (mu φ) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))) =
          1 / (2 * Real.cosh (mu φ * (R + 1 : ℕ))) := by
        field_simp [hsh_pos.ne']
      rw [hsimp]
      have hch_lo : Real.exp (mu φ * (R + 1 : ℕ)) / 2 ≤ Real.cosh (mu φ * (R + 1 : ℕ)) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(mu φ * (R + 1 : ℕ)))]
      have hfrac : 1 / (2 * Real.cosh (mu φ * (R + 1 : ℕ))) ≤ Real.exp (-(j : ℝ)) := by
        have h1 : Real.exp (j : ℝ) ≤ Real.exp (mu φ * (R + 1 : ℕ)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith)
        calc 1 / (2 * Real.cosh (mu φ * (R + 1 : ℕ)))
            ≤ 1 / Real.exp (mu φ * (R + 1 : ℕ)) :=
              one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
          _ ≤ 1 / Real.exp (j : ℝ) := one_div_le_one_div_of_le (Real.exp_pos _) h1
          _ = Real.exp (-(j : ℝ)) := by rw [one_div, Real.exp_neg]
      have hφ_hi : φ ≤ 4 * (j : ℝ) / ((R : ℝ) + 1) := by
        dsimp [φ]; push_cast
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hR0 : 0 < (R : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ hR0 hR0]; nlinarith
      have hs1 : |Real.sin (φ * y)| ≤ φ * y :=
        Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (mul_nonneg hφ0 (by exact_mod_cast (by omega : 0 ≤ y))))
      have hs2 : |Real.sin φ| ≤ φ := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hφ0)
      have hke := (mul_exp_bound (k := j)).2
      calc |Real.sin (φ * y)| * |Real.sin φ| * (1 / (2 * Real.cosh (mu φ * (R + 1 : ℕ))))
          ≤ (φ * y) * φ * Real.exp (-(j : ℝ)) :=
            mul_le_mul (mul_le_mul hs1 hs2 (abs_nonneg _) (by positivity)) hfrac (by positivity) (by positivity)
        _ = (y : ℝ) * φ ^ 2 * Real.exp (-(j : ℝ)) := by ring
        _ ≤ (y : ℝ) * (4 * (j : ℝ) / ((R : ℝ) + 1)) ^ 2 * Real.exp (-(j : ℝ)) := by
            have hsq : φ ^ 2 ≤ (4 * (j : ℝ) / ((R : ℝ) + 1)) ^ 2 :=
              sq_le_sq' (by linarith) hφ_hi
            nlinarith [Real.exp_pos (-(j : ℝ)), show (0 : ℝ) ≤ y by exact_mod_cast (by omega : 0 ≤ y)]
        _ = (16 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * ((j : ℝ) ^ 2 * Real.exp (-(j : ℝ))) := by ring
        _ ≤ (16 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * (16 * Real.exp (-(j : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hke (by positivity)
        _ = (256 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * Real.exp (-(1 / 2 : ℝ) * j) := by ring_nf
    rw [← Finset.mul_sum] at hsum
    have hg := geom_exp_bound (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (R + 1)
    calc (2 / ((R + 1 : ℕ) : ℝ)) * _
        ≤ (2 / ((R : ℝ) + 1)) * ((256 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * (2 / (1 / 2 : ℝ))) := by
          push_cast; exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))) (by positivity)
      _ = 2048 * (y : ℝ) / ((R : ℝ) + 1) ^ 3 := by ring
  · rw [GR_off hm]; positivity

theorem GR_neg_side_le {R : ℕ} (hR : 1 ≤ R) {y : ℤ} (hy : 1 ≤ y) :
    GR R (-R, y) ≤ 2048 * (y : ℝ) / ((R : ℝ) + 1) ^ 3 := by
  rw [GR_symm_x]; exact GR_side_le hR hy

/-- Exact real summation by parts on `box R` for any `u` vanishing outside `box R`. -/
lemma rby_parts_box (R : ℕ) {u : Pt → ℝ} (hu : ∀ p, p ∉ box R → u p = 0) (K : Edge → ℝ) :
    ∑ e ∈ edges ((R : ℤ) + 1), K e * rgrad u e =
    ∑ v ∈ box R,
      (K (false, v.1, v.2 - 1) - K (false, v.1 - 1, v.2 - 1) +
       K (true, v.1 - 1, v.2 - 1) - K (true, v.1 - 1, v.2)) * u v := by
  let S : ℤ := (R : ℤ) + 1
  have hdisj : Disjoint (hedges S) (vedges S) := by rw [disjoint_left]; simp [hedges, vedges]
  have hreindex : ∀ (F : Finset Edge) (φ : Edge → Pt) (ψ : Pt → Edge) (G : Edge → ℝ),
      (∀ e ∈ F, φ e ∉ box R → G e = 0) →
      (∀ v ∈ box R, ψ v ∈ F) →
      (∀ v ∈ box R, φ (ψ v) = v) →
      (∀ e ∈ F, φ e ∈ box R → ψ (φ e) = e) →
      ∑ e ∈ F, G e = ∑ v ∈ box R, G (ψ v) := by
    intro F φ ψ G hzero hmem hleft hright
    have hfilt : ∑ e ∈ F, G e = ∑ e ∈ F.filter (fun e => φ e ∈ box R), G e := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro e he hne
      simp only [mem_filter, not_and] at hne
      exact hzero e he (hne he)
    rw [hfilt]
    refine Finset.sum_nbij' φ ψ ?_ ?_ ?_ ?_ ?_
    · intro e he; exact (mem_filter.mp he).2
    · intro v hv; exact mem_filter.mpr ⟨hmem v hv, by rw [hleft v hv]; exact hv⟩
    · intro e he; exact hright e (mem_filter.mp he).1 (mem_filter.mp he).2
    · intro v hv; exact hleft v hv
    · intro e he; rw [hright e (mem_filter.mp he).1 (mem_filter.mp he).2]
  have hH1 : ∑ e ∈ hedges S, K e * u (e.2.1 + 1, e.2.2 + 1) =
      ∑ v ∈ box R, K (true, v.1 - 1, v.2 - 1) * u v :=
    hreindex (hedges S) (fun e => (e.2.1 + 1, e.2.2 + 1)) (fun v => (true, v.1 - 1, v.2 - 1)) _
      (fun e _ h => by rw [hu _ h, mul_zero])
      (by rintro ⟨x, y⟩ hp; simp only [box, mem_product, mem_Icc] at hp; simp only [hedges, mem_product, mem_singleton, mem_Icc, true_and, S]; omega)
      (by rintro ⟨x, y⟩ _; simp)
      (by rintro ⟨b, x, y⟩ he _; simp only [hedges, mem_product, mem_singleton] at he; simp [he.1])
  have hH2 : ∑ e ∈ hedges S, K e * u (e.2.1 + 1, e.2.2) =
      ∑ v ∈ box R, K (true, v.1 - 1, v.2) * u v :=
    hreindex (hedges S) (fun e => (e.2.1 + 1, e.2.2)) (fun v => (true, v.1 - 1, v.2)) _
      (fun e _ h => by rw [hu _ h, mul_zero])
      (by rintro ⟨x, y⟩ hp; simp only [box, mem_product, mem_Icc] at hp; simp only [hedges, mem_product, mem_singleton, mem_Icc, true_and, S]; omega)
      (by rintro ⟨x, y⟩ _; simp)
      (by rintro ⟨b, x, y⟩ he _; simp only [hedges, mem_product, mem_singleton] at he; simp [he.1])
  have hV1 : ∑ e ∈ vedges S, K e * u (e.2.1, e.2.2 + 1) =
      ∑ v ∈ box R, K (false, v.1, v.2 - 1) * u v :=
    hreindex (vedges S) (fun e => (e.2.1, e.2.2 + 1)) (fun v => (false, v.1, v.2 - 1)) _
      (fun e _ h => by rw [hu _ h, mul_zero])
      (by rintro ⟨x, y⟩ hp; simp only [box, mem_product, mem_Icc] at hp; simp only [vedges, mem_product, mem_singleton, mem_Icc, true_and, S]; omega)
      (by rintro ⟨x, y⟩ _; simp)
      (by rintro ⟨b, x, y⟩ he _; simp only [vedges, mem_product, mem_singleton] at he; simp [he.1])
  have hV2 : ∑ e ∈ vedges S, K e * u (e.2.1 + 1, e.2.2 + 1) =
      ∑ v ∈ box R, K (false, v.1 - 1, v.2 - 1) * u v :=
    hreindex (vedges S) (fun e => (e.2.1 + 1, e.2.2 + 1)) (fun v => (false, v.1 - 1, v.2 - 1)) _
      (fun e _ h => by rw [hu _ h, mul_zero])
      (by rintro ⟨x, y⟩ hp; simp only [box, mem_product, mem_Icc] at hp; simp only [vedges, mem_product, mem_singleton, mem_Icc, true_and, S]; omega)
      (by rintro ⟨x, y⟩ _; simp)
      (by rintro ⟨b, x, y⟩ he _; simp only [vedges, mem_product, mem_singleton] at he; simp [he.1])
  have hH : ∑ e ∈ hedges S, K e * rgrad u e =
      ∑ v ∈ box R, (K (true, v.1 - 1, v.2 - 1) - K (true, v.1 - 1, v.2)) * u v := by
    have : ∑ e ∈ hedges S, K e * rgrad u e =
        ∑ e ∈ hedges S, K e * u (e.2.1 + 1, e.2.2 + 1) -
        ∑ e ∈ hedges S, K e * u (e.2.1 + 1, e.2.2) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
      rintro ⟨b, x, y⟩ he; simp only [hedges, mem_product, mem_singleton] at he
      rcases he with ⟨rfl, _⟩; simp [rgrad]; ring
    rw [this, hH1, hH2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hV : ∑ e ∈ vedges S, K e * rgrad u e =
      ∑ v ∈ box R, (K (false, v.1, v.2 - 1) - K (false, v.1 - 1, v.2 - 1)) * u v := by
    have : ∑ e ∈ vedges S, K e * rgrad u e =
        ∑ e ∈ vedges S, K e * u (e.2.1, e.2.2 + 1) -
        ∑ e ∈ vedges S, K e * u (e.2.1 + 1, e.2.2 + 1) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
      rintro ⟨b, x, y⟩ he; simp only [vedges, mem_product, mem_singleton] at he
      rcases he with ⟨rfl, _⟩; simp [rgrad]; ring
    rw [this, hV1, hV2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [edges, Finset.sum_union hdisj, hH, hV, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Specialization of `rby_parts_box` to `K = rgrad w`: `∑ rgrad w * rgrad u = ∑ lap w * u`. -/
lemma rby_parts_lap (R : ℕ) {u : Pt → ℝ} (hu : ∀ p, p ∉ box R → u p = 0) (w : Pt → ℝ) :
    ∑ e ∈ edges ((R : ℤ) + 1), rgrad w e * rgrad u e =
    ∑ v ∈ box R, lap w v * u v := by
  rw [rby_parts_box R hu (rgrad w)]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  unfold rgrad lap
  simp only [if_true, if_false]
  ring_nf

/-- Outer positive boundary of `box R`: adjacent to `box R` with `y ≥ 1`. -/
def outerPlus (R : ℕ) : Finset Pt :=
  ((Icc (-(R : ℤ)) R).image (fun x => (x, (R : ℤ) + 1))) ∪
  (((Icc (1 : ℤ) R).image (fun y => ((R : ℤ) + 1, y))) ∪
   ((Icc (1 : ℤ) R).image (fun y => (-(R : ℤ) - 1, y))))

/-- Boundary weight `p_R(w) = GR R (neighbor in box R)`. -/
def pR (R : ℕ) (w : Pt) : ℝ :=
  if w.2 = (R : ℤ) + 1 then GR R (w.1, R)
  else if w.1 = (R : ℤ) + 1 then GR R (R, w.2)
  else if w.1 = -(R : ℤ) - 1 then GR R (-R, w.2)
  else 0

lemma pR_nonneg (R : ℕ) (w : Pt) : 0 ≤ pR R w := by
  unfold pR; split_ifs <;> exact GR_nonneg R _

lemma pR_le {R : ℕ} (hR : 1 ≤ R) {w : Pt} (hw : w ∈ outerPlus R) :
    pR R w ≤ 2048 * (w.2 : ℝ) / ((R : ℝ) + 1) ^ 3 := by
  simp only [outerPlus, mem_union, mem_image, mem_Icc] at hw
  rcases hw with ⟨x, hx, rfl⟩ | (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · simp only [pR, if_true]
    calc GR R (x, R) ≤ 512 / ((R : ℝ) + 1) ^ 2 := GR_top_le hR x
      _ = 512 * ((R : ℝ) + 1) / ((R : ℝ) + 1) ^ 3 := by field_simp
      _ ≤ 2048 * ((R + 1 : ℤ) : ℝ) / ((R : ℝ) + 1) ^ 3 := by push_cast; gcongr; norm_num
  · have h1 : y ≠ (R : ℤ) + 1 := by omega
    simp only [pR, h1, if_false, if_true]
    exact GR_side_le hR hy.1
  · have h1 : y ≠ (R : ℤ) + 1 := by omega
    have h2 : -(R : ℤ) - 1 ≠ (R : ℤ) + 1 := by omega
    simp only [pR, h1, h2, if_false, if_true]
    exact GR_neg_side_le hR hy.1

/-- Discrete Green's representation on `box R` for any function `f` with `f(x, 0) = 0`. -/
theorem green_repr {R : ℕ} (hR : 1 ≤ R) {f : Pt → ℝ} (hf0 : ∀ x : ℤ, f (x, 0) = 0) :
    f (0, 1) = ∑ v ∈ box R, GR R v * lap f v + ∑ w ∈ outerPlus R, f w * pR R w := by
  let fIn : Pt → ℝ := fun p => if p ∈ box R then f p else 0
  let fOut : Pt → ℝ := fun p => if p ∈ box R then 0 else f p
  have hf_eq : ∀ p, f p = fIn p + fOut p := fun p => by dsimp [fIn, fOut]; split_ifs <;> ring
  have h1 : ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad fIn e = f (0, 1) := by
    rw [rby_parts_lap R (fun p hp => if_neg hp) (GR R)]
    have hcongr : ∑ v ∈ box R, lap (GR R) v * fIn v =
        ∑ v ∈ box R, if v = (0, 1) then f (0, 1) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [GR_lap hv]; dsimp [fIn]; rw [if_pos hv]
      by_cases he : v = (0, 1) <;> simp [he]
    rw [hcongr, Finset.sum_ite_eq']
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ box R := by simp [box]; omega
    simp [h01]
  have h2 : ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad f e =
      ∑ v ∈ box R, GR R v * lap f v := by
    have hcomm : ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad f e =
        ∑ e ∈ edges ((R : ℤ) + 1), rgrad f e * rgrad (GR R) e :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, rby_parts_lap R (fun p hp => GR_off hp) f]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h3 : ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad fOut e =
      - ∑ w ∈ outerPlus R, f w * pR R w := by
    have hH : ∑ e ∈ hedges S, rgrad (GR R) e * rgrad fOut e =
        - ∑ x ∈ Icc (-(R : ℤ)) R, f (x, (R : ℤ) + 1) * GR R (x, R) := by
      have hterm : ∀ e ∈ hedges S, rgrad (GR R) e * rgrad fOut e =
          if e.2.2 = (R : ℤ) ∧ -(R : ℤ) ≤ e.2.1 + 1 ∧ e.2.1 + 1 ≤ R then
            - f (e.2.1 + 1, (R : ℤ) + 1) * GR R (e.2.1 + 1, R)
          else 0 := by
        rintro ⟨b, x, y⟩ he
        simp only [hedges, mem_product, mem_singleton, mem_Icc, S] at he
        rcases he with ⟨rfl, hx, hy⟩
        by_cases hcond : y = (R : ℤ) ∧ -(R : ℤ) ≤ x + 1 ∧ x + 1 ≤ R
        · rcases hcond with ⟨rfl, hx1, hx2⟩
          have hnb : (x + 1, (R : ℤ) + 1) ∉ box R := by simp [box]; omega
          have hm : (x + 1, (R : ℤ)) ∈ box R := by simp [box]; omega
          rw [if_pos ⟨rfl, hx1, hx2⟩]
          simp [rgrad, fOut, hnb, hm, GR_off hnb]; ring
        · rw [if_neg hcond]
          by_cases hx' : -(R : ℤ) ≤ x + 1 ∧ x + 1 ≤ R
          · have hyne : y ≠ (R : ℤ) := fun e => hcond ⟨e, hx'⟩
            by_cases hy0 : y = 0
            · subst hy0
              have hnb : (x + 1, (0 : ℤ)) ∉ box R := by simp [box]
              have hm : (x + 1, (1 : ℤ)) ∈ box R := by simp [box]; omega
              simp [rgrad, fOut, hnb, hm, GR_off hnb, hf0]
            · have m1 : (x + 1, y + 1) ∈ box R := by simp [box]; omega
              have m2 : (x + 1, y) ∈ box R := by simp [box]; omega
              simp [rgrad, fOut, m1, m2]
          · have m1 : (x + 1, y + 1) ∉ box R := by simp [box]; omega
            have m2 : (x + 1, y) ∉ box R := by simp [box]; omega
            simp [rgrad, fOut, m1, m2, GR_off m1, GR_off m2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hbij : ∑ e ∈ (hedges S).filter (fun e => e.2.2 = (R : ℤ) ∧ -(R : ℤ) ≤ e.2.1 + 1 ∧ e.2.1 + 1 ≤ R),
            (- f (e.2.1 + 1, (R : ℤ) + 1) * GR R (e.2.1 + 1, R)) =
          ∑ x ∈ Icc (-(R : ℤ)) R, (- f (x, (R : ℤ) + 1) * GR R (x, R)) := by
        refine Finset.sum_nbij' (fun e => e.2.1 + 1) (fun x => (true, x - 1, (R : ℤ)))
          ?_ ?_ ?_ ?_ ?_
        · intro e he; simp only [mem_filter, mem_Icc] at he ⊢; exact he.2.2
        · intro x hx; simp only [mem_filter, hedges, mem_product, mem_singleton, mem_Icc, S] at hx ⊢; omega
        · rintro ⟨b, x, y⟩ he; simp only [mem_filter, hedges, mem_product, mem_singleton, S] at he; simp [he.1.1, he.2.1]
        · intro x _; simp
        · intro e _; simp
      rw [hbij]; simp [Finset.sum_neg_distrib]
    have hV : ∑ e ∈ vedges S, rgrad (GR R) e * rgrad fOut e =
        - ∑ y ∈ Icc (1 : ℤ) R, f ((R : ℤ) + 1, y) * GR R (R, y) -
        ∑ y ∈ Icc (1 : ℤ) R, f (-(R : ℤ) - 1, y) * GR R (-R, y) := by
      have hterm : ∀ e ∈ vedges S, rgrad (GR R) e * rgrad fOut e =
          (if e.2.1 = (R : ℤ) ∧ 1 ≤ e.2.2 + 1 ∧ e.2.2 + 1 ≤ R then
            - f ((R : ℤ) + 1, e.2.2 + 1) * GR R (R, e.2.2 + 1)
          else 0) +
          (if e.2.1 = -(R : ℤ) - 1 ∧ 1 ≤ e.2.2 + 1 ∧ e.2.2 + 1 ≤ R then
            - f (-(R : ℤ) - 1, e.2.2 + 1) * GR R (-R, e.2.2 + 1)
          else 0) := by
        rintro ⟨b, x, y⟩ he
        simp only [vedges, mem_product, mem_singleton, mem_Icc, S] at he
        rcases he with ⟨rfl, hx, hy⟩
        by_cases hy' : 1 ≤ y + 1 ∧ y + 1 ≤ R
        · by_cases hR1 : x = (R : ℤ)
          · subst hR1
            have hne : (R : ℤ) ≠ -(R : ℤ) - 1 := by omega
            have hm : ((R : ℤ), y + 1) ∈ box R := by simp [box]; omega
            have hnb : ((R : ℤ) + 1, y + 1) ∉ box R := by simp [box]; omega
            rw [if_pos ⟨rfl, hy'⟩, if_neg (fun h => hne h.1), add_zero]
            simp [rgrad, fOut, hm, hnb, GR_off hnb]; ring
          · by_cases hL1 : x = -(R : ℤ) - 1
            · subst hL1
              have hne : -(R : ℤ) - 1 ≠ (R : ℤ) := by omega
              have hnb : (-(R : ℤ) - 1, y + 1) ∉ box R := by simp [box]; omega
              have hm : (-(R : ℤ), y + 1) ∈ box R := by simp [box]; omega
              rw [if_neg (fun h => hne h.1), if_pos ⟨rfl, hy'⟩, zero_add]
              simp [rgrad, fOut, hm, hnb, GR_off hnb, show -(R : ℤ) - 1 + 1 = -(R : ℤ) by omega]; ring
            · have m1 : (x, y + 1) ∈ box R := by simp [box]; omega
              have m2 : (x + 1, y + 1) ∈ box R := by simp [box]; omega
              rw [if_neg (fun h => hR1 h.1), if_neg (fun h => hL1 h.1), add_zero]
              simp [rgrad, fOut, m1, m2]
        · have m1 : (x, y + 1) ∉ box R := by simp [box]; omega
          have m2 : (x + 1, y + 1) ∉ box R := by simp [box]; omega
          rw [if_neg (fun h => hy' h.2), if_neg (fun h => hy' h.2), add_zero]
          simp [rgrad, fOut, m1, m2, GR_off m1, GR_off m2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hR_sum : ∑ e ∈ (vedges S).filter (fun e => e.2.1 = (R : ℤ) ∧ 1 ≤ e.2.2 + 1 ∧ e.2.2 + 1 ≤ R),
            (- f ((R : ℤ) + 1, e.2.2 + 1) * GR R (R, e.2.2 + 1)) =
          ∑ y ∈ Icc (1 : ℤ) R, (- f ((R : ℤ) + 1, y) * GR R (R, y)) := by
        refine Finset.sum_nbij' (fun e => e.2.2 + 1) (fun y => (false, (R : ℤ), y - 1))
          ?_ ?_ ?_ ?_ ?_
        · intro e he; simp only [mem_filter, mem_Icc] at he ⊢; exact he.2.2
        · intro y hy; simp only [mem_filter, vedges, mem_product, mem_singleton, mem_Icc, S] at hy ⊢; omega
        · rintro ⟨b, x, y⟩ he; simp only [mem_filter, vedges, mem_product, mem_singleton, S] at he; simp [he.1.1, he.2.1]
        · intro y _; simp
        · intro e _; simp
      have hL_sum : ∑ e ∈ (vedges S).filter (fun e => e.2.1 = -(R : ℤ) - 1 ∧ 1 ≤ e.2.2 + 1 ∧ e.2.2 + 1 ≤ R),
            (- f (-(R : ℤ) - 1, e.2.2 + 1) * GR R (-R, e.2.2 + 1)) =
          ∑ y ∈ Icc (1 : ℤ) R, (- f (-(R : ℤ) - 1, y) * GR R (-R, y)) := by
        refine Finset.sum_nbij' (fun e => e.2.2 + 1) (fun y => (false, -(R : ℤ) - 1, y - 1))
          ?_ ?_ ?_ ?_ ?_
        · intro e he; simp only [mem_filter, mem_Icc] at he ⊢; exact he.2.2
        · intro y hy; simp only [mem_filter, vedges, mem_product, mem_singleton, mem_Icc, S] at hy ⊢; omega
        · rintro ⟨b, x, y⟩ he; simp only [mem_filter, vedges, mem_product, mem_singleton, S] at he; simp [he.1.1, he.2.1]
        · intro y _; simp
        · intro e _; simp
      rw [hR_sum, hL_sum]; simp [Finset.sum_neg_distrib]; ring
    have houter : ∑ w ∈ outerPlus R, f w * pR R w =
        (∑ x ∈ Icc (-(R : ℤ)) R, f (x, (R : ℤ) + 1) * GR R (x, R)) +
        (∑ y ∈ Icc (1 : ℤ) R, f ((R : ℤ) + 1, y) * GR R (R, y)) +
        (∑ y ∈ Icc (1 : ℤ) R, f (-(R : ℤ) - 1, y) * GR R (-R, y)) := by
      let T := (Icc (-(R : ℤ)) R).image (fun x => (x, (R : ℤ) + 1))
      let A := (Icc (1 : ℤ) R).image (fun y => ((R : ℤ) + 1, y))
      let B := (Icc (1 : ℤ) R).image (fun y => (-(R : ℤ) - 1, y))
      have dAB : Disjoint A B := by
        rw [disjoint_left]; intro w ha hb
        simp only [A, B, mem_image, mem_Icc] at ha hb
        rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h⟩; have := congrArg Prod.fst h; omega
      have dTAB : Disjoint T (A ∪ B) := by
        rw [disjoint_left]; intro w ht hab
        simp only [T, A, B, mem_union, mem_image, mem_Icc] at ht hab
        rcases ht with ⟨_, _, rfl⟩
        rcases hab with ⟨_, hy, h⟩ | ⟨_, hy, h⟩ <;> (have := congrArg Prod.snd h; omega)
      change ∑ w ∈ T ∪ (A ∪ B), f w * pR R w = _
      rw [Finset.sum_union dTAB, Finset.sum_union dAB, ← add_assoc]
      congr 1
      · congr 1
        · rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]
          exact Finset.sum_congr rfl fun x _ => by simp [pR]
        · rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.snd h)]
          exact Finset.sum_congr rfl fun y hy => by
            simp only [mem_Icc] at hy
            simp [pR, show y ≠ (R : ℤ) + 1 by omega]
      · rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.snd h)]
        exact Finset.sum_congr rfl fun y hy => by
          simp only [mem_Icc] at hy
          simp [pR, show y ≠ (R : ℤ) + 1 by omega, show -(R : ℤ) - 1 ≠ (R : ℤ) + 1 by omega]
    rw [edges, Finset.sum_union hdisj, hH, hV, houter]
    ring
  have hadd : ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad f e =
      ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad fIn e +
      ∑ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e * rgrad fOut e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : rgrad f e = rgrad fIn e + rgrad fOut e := by
      unfold rgrad; rw [hf_eq, hf_eq, hf_eq, hf_eq]; split_ifs <;> ring
    rw [this]; ring
  linarith [h1, h2, h3, hadd]

/-! ## Caccioppoli `L¹` gradient bound on `GR R` -/

/-- The `L∞` half-plane radius `max(|x|, y)` (for `y ≥ 0`). -/
def rho (p : Pt) : ℕ := max p.1.natAbs p.2.toNat

/-- Source and target vertices of an oriented edge (matching `rgrad u e = u (etip e) - u (ebase e)`). -/
def etail : Edge → Pt
  | (true, x, y) => (x + 1, y + 1)
  | (false, x, y) => (x, y + 1)

def ehead : Edge → Pt
  | (true, x, y) => (x + 1, y)
  | (false, x, y) => (x + 1, y + 1)

lemma rgrad_eq_sub (u : Pt → ℝ) (e : Edge) : rgrad u e = u (etail e) - u (ehead e) := by
  rcases e with ⟨b, x, y⟩; cases b <;> rfl

lemma rho_step_le_one (e : Edge) (hy : 0 ≤ e.2.2) :
    |(rho (etail e) : ℝ) - (rho (ehead e) : ℝ)| ≤ 1 := by
  rcases e with ⟨b, x, y⟩
  have h1 : (rho (etail (b, x, y)) : ℤ) - rho (ehead (b, x, y)) ≤ 1 ∧
      (rho (ehead (b, x, y)) : ℤ) - rho (etail (b, x, y)) ≤ 1 := by
    cases b <;> simp only [etail, ehead, rho] <;> omega
  rw [abs_le]
  constructor <;> exact_mod_cast (by omega : -1 ≤ (rho (etail (b, x, y)) : ℤ) - rho (ehead (b, x, y)) ∧
    (rho (etail (b, x, y)) : ℤ) - rho (ehead (b, x, y)) ≤ 1)

/-- Piecewise-linear cutoff supported in `(r/2, 4r)` and equal to `1` on `[r, 2r]`. -/
def eta (r : ℕ) (p : Pt) : ℝ :=
  let t : ℝ := (rho p : ℝ)
  if t ≤ (r : ℝ) / 2 then 0
  else if t ≤ (r : ℝ) then (2 * t - r) / r
  else if t ≤ 2 * (r : ℝ) then 1
  else if t ≤ 4 * (r : ℝ) then (4 * r - t) / (2 * r)
  else 0

lemma eta_zero_small {r : ℕ} (hr : 4 ≤ r) : eta r (0, 1) = 0 := by
  unfold eta rho
  have hr' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  simp only [Int.natAbs_zero, show (1 : ℤ).toNat = 1 by rfl, Nat.zero_max, Nat.cast_one]
  rw [if_pos (by linarith)]

lemma eta_eq_one' {r : ℕ} (hr : 1 ≤ r) {p : Pt} (h1 : r ≤ rho p) (h2 : rho p ≤ 2 * r) :
    eta r p = 1 := by
  unfold eta
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have ht1 : (r : ℝ) ≤ (rho p : ℝ) := by exact_mod_cast h1
  have ht2 : (rho p : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast h2
  rw [if_neg (by linarith)]
  by_cases h : (rho p : ℝ) ≤ (r : ℝ)
  · rw [if_pos h]; have heq : (rho p : ℝ) = r := by linarith; rw [heq]; field_simp; ring
  · rw [if_neg h, if_pos ht2]

lemma eta_lipschitz {r : ℕ} (hr : 1 ≤ r) (t1 t2 : ℝ) :
    |(if t1 ≤ (r : ℝ) / 2 then 0 else if t1 ≤ (r : ℝ) then (2 * t1 - r) / r
      else if t1 ≤ 2 * (r : ℝ) then 1 else if t1 ≤ 4 * (r : ℝ) then (4 * r - t1) / (2 * r) else 0) -
     (if t2 ≤ (r : ℝ) / 2 then 0 else if t2 ≤ (r : ℝ) then (2 * t2 - r) / r
      else if t2 ≤ 2 * (r : ℝ) then 1 else if t2 ≤ 4 * (r : ℝ) then (4 * r - t2) / (2 * r) else 0)| ≤
    (2 / (r : ℝ)) * |t1 - t2| := by
  have hr' : (0 : ℝ) < (r : ℝ) := by positivity
  let g (t : ℝ) := max 0 (min 1 (min ((2 * t - r) / r) ((4 * r - t) / (2 * r))))
  have heq : ∀ t : ℝ, (if t ≤ (r : ℝ) / 2 then 0 else if t ≤ (r : ℝ) then (2 * t - r) / r
      else if t ≤ 2 * (r : ℝ) then 1 else if t ≤ 4 * (r : ℝ) then (4 * r - t) / (2 * r) else 0) = g t := by
    intro t; dsimp [g]
    split_ifs with h1 h2 h3 h4
    · rw [min_eq_left (by rw [div_le_div_iff₀ hr' (by positivity)]; linarith : (2 * t - r) / r ≤ (4 * r - t) / (2 * r))]
      rw [min_eq_right (by rw [div_le_one hr']; linarith)]
      rw [max_eq_left (by rw [div_nonpos_iff]; right; exact ⟨by linarith, hr'.le⟩)]
    · rw [min_eq_left (by rw [div_le_div_iff₀ hr' (by positivity)]; linarith)]
      rw [min_eq_right (by rw [div_le_one hr']; linarith)]
      rw [max_eq_right (by rw [div_nonneg_iff]; left; exact ⟨by linarith, hr'.le⟩)]
    · rw [min_eq_left (le_min (by rw [le_div_iff₀ hr']; linarith) (by rw [le_div_iff₀ (by positivity)]; linarith))]
      norm_num
    · rw [min_eq_right (by rw [div_le_div_iff₀ (by positivity) hr']; linarith)]
      rw [min_eq_right (by rw [div_le_one (by positivity)]; linarith)]
      rw [max_eq_right (by rw [div_nonneg_iff]; left; exact ⟨by linarith, by positivity⟩)]
    · rw [min_eq_right (by rw [div_le_div_iff₀ (by positivity) hr']; linarith)]
      rw [min_eq_right (by rw [div_le_one (by positivity)]; linarith)]
      rw [max_eq_left (by rw [div_nonpos_iff]; right; exact ⟨by linarith, by positivity⟩)]
  rw [heq t1, heq t2]
  have h1 : |(2 * t1 - r) / r - (2 * t2 - r) / r| ≤ (2 / r) * |t1 - t2| := by
    have : (2 * t1 - r) / r - (2 * t2 - r) / r = (2 / r) * (t1 - t2) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
  have h2 : |(4 * r - t1) / (2 * r) - (4 * r - t2) / (2 * r)| ≤ (2 / r) * |t1 - t2| := by
    have : (4 * r - t1) / (2 * r) - (4 * r - t2) / (2 * r) = -(1 / (2 * r)) * (t1 - t2) := by ring
    rw [this, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have : 1 / (2 * (r : ℝ)) ≤ 2 / (r : ℝ) := by rw [div_le_div_iff₀ (by positivity) hr']; linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hmin : ∀ a b c d C : ℝ, |a - c| ≤ C → |b - d| ≤ C → |min a b - min c d| ≤ C := by
    intro a b c d C hac hbd
    rw [abs_le] at hac hbd ⊢
    constructor
    · exact le_sub_iff_add_le.mpr (le_min (by linarith [min_le_left c d]) (by linarith [min_le_right c d]))
    · exact sub_le_iff_le_add.mpr (by
        rcases le_total c d with h | h
        · rw [min_eq_left h]; linarith [min_le_left a b]
        · rw [min_eq_right h]; linarith [min_le_right a b])
  have hmax : ∀ a b c d C : ℝ, |a - c| ≤ C → |b - d| ≤ C → |max a b - max c d| ≤ C := by
    intro a b c d C hac hbd
    rw [abs_le] at hac hbd ⊢
    constructor
    · exact le_sub_iff_add_le.mpr (by
        rcases le_total c d with h | h
        · rw [max_eq_right h]; linarith [le_max_right a b]
        · rw [max_eq_left h]; linarith [le_max_left a b])
    · exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d]))
  exact hmax 0 _ 0 _ _ (by simp; positivity) (hmin 1 _ 1 _ _ (by simp; positivity) (hmin _ _ _ _ _ h1 h2))

lemma eta_edge_diff {r : ℕ} (hr : 1 ≤ r) (e : Edge) (hy : 0 ≤ e.2.2) :
    |eta r (etail e) - eta r (ehead e)| ≤ 2 / (r : ℝ) := by
  calc |eta r (etail e) - eta r (ehead e)|
      ≤ (2 / (r : ℝ)) * |(rho (etail e) : ℝ) - (rho (ehead e) : ℝ)| := eta_lipschitz hr _ _
    _ ≤ (2 / (r : ℝ)) * 1 := mul_le_mul_of_nonneg_left (rho_step_le_one e hy) (by positivity)
    _ = 2 / (r : ℝ) := mul_one _

/-- Elementary Caccioppoli algebraic inequality for all real numbers. -/
private lemma cacc_alg (a b s t : ℝ) :
    s ^ 2 * (a - b) ^ 2 ≤ 2 * (a - b) * (s ^ 2 * a - t ^ 2 * b) + 4 * (a ^ 2 + b ^ 2) * (s - t) ^ 2 := by
  nlinarith [sq_nonneg (s * (a + b) - 2 * t * b), sq_nonneg ((a - b) * (s - t))]

private lemma cacc_alg_sym (a b s t : ℝ) :
    max s t ^ 2 * (a - b) ^ 2 ≤
    2 * (a - b) * (s ^ 2 * a - t ^ 2 * b) + 4 * (a ^ 2 + b ^ 2) * (s - t) ^ 2 := by
  rcases le_total t s with h | h
  · rw [max_eq_left h]; exact cacc_alg a b s t
  · rw [max_eq_right h]
    have := cacc_alg b a t s
    linarith

/-- Annulus edges touching `{p ∈ box R : r ≤ rho p ≤ 2r}`. -/
def annEdges (r R : ℕ) : Finset Edge :=
  (edges ((R : ℤ) + 1)).filter fun e =>
    (etail e ∈ box R ∧ r ≤ rho (etail e) ∧ rho (etail e) ≤ 2 * r) ∨
    (ehead e ∈ box R ∧ r ≤ rho (ehead e) ∧ rho (ehead e) ≤ 2 * r)

private lemma wide_card_le (r : ℕ) (hr : 4 ≤ r) :
    ((edges (4 * (r : ℤ) + 1))).card ≤ 200 * r ^ 2 := by
  rw [edges, card_union_of_disjoint (by rw [disjoint_left]; simp [hedges, vedges])]
  simp only [hedges, vedges, card_product, card_singleton, one_mul, Int.card_Icc]
  have ha : (4 * (r : ℤ) + 1 - 1 + 1 - -(4 * (r : ℤ) + 1)).toNat = 8 * r + 2 := by omega
  have hb : (4 * (r : ℤ) + 1 + 1 - 0).toNat = 4 * r + 2 := by omega
  have hc : (4 * (r : ℤ) + 1 + 1 - -(4 * (r : ℤ) + 1)).toNat = 8 * r + 3 := by omega
  have hd : (4 * (r : ℤ) + 1 - 1 + 1 - 0).toNat = 4 * r + 1 := by omega
  rw [ha, hb, hc, hd]
  nlinarith

/-- Caccioppoli `L¹` bound on each dyadic annulus `r ≥ 4`. -/
theorem GR_annulus_l1 {r R : ℕ} (hr : 4 ≤ r) :
    ∑ e ∈ annEdges r R, |rgrad (GR R) e| ≤ 8000 := by
  let S : ℤ := (R : ℤ) + 1
  let test : Pt → ℝ := fun p => (eta r p) ^ 2 * GR R p
  have hzero : ∑ e ∈ edges S, rgrad (GR R) e * rgrad test e = 0 := by
    rw [rby_parts_lap R (fun p hp => by simp [test, GR_off hp]) (GR R)]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [GR_lap hv]
    by_cases h : v = (0, 1)
    · subst h; simp [test, eta_zero_small hr]
    · simp [h]
  have hL2 : ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2 ≤ 1020000 / (r : ℝ) ^ 2 := by
    have hsum1 : ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2 ≤
        ∑ e ∈ edges S, max (eta r (etail e)) (eta r (ehead e)) ^ 2 * (rgrad (GR R) e) ^ 2 := by
      calc ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2
          = ∑ e ∈ annEdges r R, max (eta r (etail e)) (eta r (ehead e)) ^ 2 * (rgrad (GR R) e) ^ 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [annEdges, mem_filter] at he
            have h1 : max (eta r (etail e)) (eta r (ehead e)) = 1 := by
              have hb : ∀ p, eta r p ≤ 1 := fun p => by
                unfold eta; split_ifs with a b c d
                · norm_num
                · rw [div_le_one (by positivity)]; linarith
                · norm_num
                · rw [div_le_one (by positivity)]; linarith
                · norm_num
              rcases he.2 with ⟨_, hlo, hhi⟩ | ⟨_, hlo, hhi⟩
              · exact le_antisymm (max_le (hb _) (hb _)) (by rw [← eta_eq_one' (by omega) hlo hhi]; exact le_max_left _ _)
              · exact le_antisymm (max_le (hb _) (hb _)) (by rw [← eta_eq_one' (by omega) hlo hhi]; exact le_max_right _ _)
            rw [h1, one_pow, one_mul]
        _ ≤ ∑ e ∈ edges S, max (eta r (etail e)) (eta r (ehead e)) ^ 2 * (rgrad (GR R) e) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have hsum2 : ∑ e ∈ edges S, max (eta r (etail e)) (eta r (ehead e)) ^ 2 * (rgrad (GR R) e) ^ 2 ≤
        4 * ∑ e ∈ edges S, ((GR R (etail e)) ^ 2 + (GR R (ehead e)) ^ 2) *
          (eta r (etail e) - eta r (ehead e)) ^ 2 := by
      have hterm := Finset.sum_le_sum (s := edges S) fun e _ => by
        simpa only [rgrad_eq_sub, test] using cacc_alg_sym (GR R (etail e)) (GR R (ehead e)) (eta r (etail e)) (eta r (ehead e))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hzero, mul_zero, zero_add] at hterm
      exact hterm
    let W : Finset Edge := edges (4 * (r : ℤ) + 1)
    have hterm_le : ∀ e ∈ edges S,
        ((GR R (etail e)) ^ 2 + (GR R (ehead e)) ^ 2) * (eta r (etail e) - eta r (ehead e)) ^ 2 ≤
        if e ∈ W then (2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2 else 0 := by
      intro e he
      have hy : 0 ≤ e.2.2 := by
        rcases e with ⟨b, x, y⟩
        simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc] at he
        rcases he with ⟨_, _, hy'⟩ | ⟨_, _, hy'⟩ <;> omega
      by_cases hdiff : eta r (etail e) = eta r (ehead e)
      · rw [hdiff, sub_self, zero_pow (by norm_num), mul_zero]; split_ifs <;> positivity
      · have hrho_bound : (r : ℝ) / 2 ≤ rho (etail e) ∧ rho (etail e) ≤ 4 * (r : ℝ) ∧
            (r : ℝ) / 2 ≤ rho (ehead e) ∧ rho (ehead e) ≤ 4 * (r : ℝ) := by
          have hd := rho_step_le_one e hy
          have hmem_one : ((r : ℝ) / 2 < rho (etail e) ∧ (rho (etail e) : ℝ) < 4 * r) ∨
              ((r : ℝ) / 2 < rho (ehead e) ∧ (rho (ehead e) : ℝ) < 4 * r) := by
            by_contra hno; push_neg at hno
            have ez : ∀ p : Pt, ((rho p : ℝ) ≤ r / 2 ∨ 4 * r ≤ rho p) → eta r p = 0 := by
              intro p hp; unfold eta
              rcases hp with h | h
              · rw [if_pos h]
              · split_ifs with a b c d
                · rfl
                · exfalso; linarith [show (4 : ℝ) ≤ r by exact_mod_cast hr]
                · exfalso; linarith [show (4 : ℝ) ≤ r by exact_mod_cast hr]
                · have : (rho p : ℝ) = 4 * r := by linarith
                  rw [this]; ring
                · rfl
            have ha := ez (etail e) (by by_cases h' : (rho (etail e) : ℝ) ≤ r / 2; exact Or.inl h'; exact Or.inr (hno.1 (by linarith)))
            have hb := ez (ehead e) (by by_cases h' : (rho (ehead e) : ℝ) ≤ r / 2; exact Or.inl h'; exact Or.inr (hno.2 (by linarith)))
            exact hdiff (ha.trans hb.symm)
          rw [abs_le] at hd
          rcases hmem_one with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (
            have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
        have heW : e ∈ W := by
          rcases e with ⟨b, x, y⟩
          have h1 : (rho (etail (b, x, y)) : ℤ) ≤ 4 * r := by exact_mod_cast hrho_bound.2.1
          have h2 : (rho (ehead (b, x, y)) : ℤ) ≤ 4 * r := by exact_mod_cast hrho_bound.2.2.2
          cases b <;> simp only [W, edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
            etail, ehead, rho] at h1 h2 ⊢ <;> omega
        rw [if_pos heW]
        have hGR_le : ∀ p : Pt, (r : ℝ) / 2 ≤ rho p → 0 ≤ GR R p ∧ GR R p ≤ 4 * Real.pi / r := by
          rintro ⟨x, y⟩ hp
          by_cases hy1 : 1 ≤ y
          · have ⟨hnn, hdec⟩ := GR_decay (R := R) hy1
            refine ⟨hnn, hdec.trans ?_⟩
            have hmax_eq : max |(x : ℝ)| (y : ℝ) = (rho (x, y) : ℝ) := by
              unfold rho
              have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast (by omega : 0 ≤ y)
              have hyt : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
              have hxt : (x.natAbs : ℝ) = |(x : ℝ)| := by exact_mod_cast Int.cast_natAbs x
              rw [Nat.cast_max, hxt, hyt]
            rw [hmax_eq]
            calc 2 * Real.pi / (rho (x, y) : ℝ)
                ≤ 2 * Real.pi / ((r : ℝ) / 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hp
              _ = 4 * Real.pi / r := by ring
          · have hnb : (x, y) ∉ box R := by simp [box]; omega
            rw [GR_off hnb]; exact ⟨le_rfl, by positivity⟩
        have ha := hGR_le (etail e) hrho_bound.1
        have hb := hGR_le (ehead e) hrho_bound.2.2.1
        have hd := eta_edge_diff (by omega) e hy
        have hsq_a : (GR R (etail e)) ^ 2 ≤ (4 * Real.pi / r) ^ 2 := by nlinarith
        have hsq_b : (GR R (ehead e)) ^ 2 ≤ (4 * Real.pi / r) ^ 2 := by nlinarith
        have hsq_d : (eta r (etail e) - eta r (ehead e)) ^ 2 ≤ (2 / (r : ℝ)) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_pos (by positivity)])
        nlinarith
    have hsum3 : ∑ e ∈ edges S, ((GR R (etail e)) ^ 2 + (GR R (ehead e)) ^ 2) *
          (eta r (etail e) - eta r (ehead e)) ^ 2 ≤
        (W.card : ℝ) * ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2) := by
      calc _ ≤ ∑ e ∈ edges S, if e ∈ W then (2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2 else 0 :=
            Finset.sum_le_sum hterm_le
        _ = ∑ e ∈ (edges S).filter (· ∈ W), ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2) := by
            rw [← Finset.sum_filter]
        _ ≤ ∑ _e ∈ W, ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (mem_filter.mp he).2) (fun _ _ _ => by positivity)
        _ = (W.card : ℝ) * ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hWc : (W.card : ℝ) ≤ 200 * (r : ℝ) ^ 2 := by exact_mod_cast wide_card_le r hr
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
    calc ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2
        ≤ 4 * ((W.card : ℝ) * ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2)) :=
          hsum1.trans (hsum2.trans (mul_le_mul_of_nonneg_left hsum3 (by norm_num)))
      _ ≤ 4 * ((200 * (r : ℝ) ^ 2) * ((2 * (4 * 3.15 / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2)) := by
          gcongr
      _ ≤ 1020000 / (r : ℝ) ^ 2 := by
          field_simp [hr0.ne']; norm_num
  have hcard : (annEdges r R).card ≤ 50 * r ^ 2 := by
    have hsub : annEdges r R ⊆ edges (2 * (r : ℤ) + 1) := by
      intro e he
      simp only [annEdges, mem_filter] at he
      rcases e with ⟨b, x, y⟩
      rcases he.2 with ⟨_, _, hhi⟩ | ⟨_, _, hhi⟩ <;> (
        cases b <;> simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
          etail, ehead, rho] at he hhi ⊢ <;> omega)
    calc (annEdges r R).card ≤ (edges (2 * (r : ℤ) + 1)).card := Finset.card_le_card hsub
      _ ≤ 50 * r ^ 2 := by
          rw [edges, card_union_of_disjoint (by rw [disjoint_left]; simp [hedges, vedges])]
          simp only [hedges, vedges, card_product, card_singleton, one_mul, Int.card_Icc]
          have ha : (2 * (r : ℤ) + 1 - 1 + 1 - -(2 * (r : ℤ) + 1)).toNat = 4 * r + 2 := by omega
          have hb : (2 * (r : ℤ) + 1 + 1 - 0).toNat = 2 * r + 2 := by omega
          have hc : (2 * (r : ℤ) + 1 + 1 - -(2 * (r : ℤ) + 1)).toNat = 4 * r + 3 := by omega
          have hd : (2 * (r : ℤ) + 1 - 1 + 1 - 0).toNat = 2 * r + 1 := by omega
          rw [ha, hb, hc, hd]; nlinarith
  have hcs : (∑ e ∈ annEdges r R, |rgrad (GR R) e|) ^ 2 ≤
      ((annEdges r R).card : ℝ) * ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (annEdges r R) (fun _ => (1 : ℝ)) (fun e => |rgrad (GR R) e|)
    simpa [sq_abs] using this
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  have hsq : (∑ e ∈ annEdges r R, |rgrad (GR R) e|) ^ 2 ≤ (8000 : ℝ) ^ 2 := by
    calc (∑ e ∈ annEdges r R, |rgrad (GR R) e|) ^ 2
        ≤ (50 * (r : ℝ) ^ 2) * (1020000 / (r : ℝ) ^ 2) :=
          hcs.trans (mul_le_mul (by exact_mod_cast hcard) hL2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = 51000000 := by field_simp [hr0.ne']; norm_num
      _ ≤ (8000 : ℝ) ^ 2 := by norm_num
  nlinarith [Finset.sum_nonneg (s := annEdges r R) (fun e _ => abs_nonneg (rgrad (GR R) e))]

/-- Full `L¹` gradient bound: `∑ e ∈ edges (R+1), |rgrad (GR R) e| ≤ 25000 * log (R + 2)`. -/
theorem GR_l1_grad {R : ℕ} (hR : 1 ≤ R) :
    ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e| ≤ 25000 * Real.log ((R : ℝ) + 2) := by
  let core : Finset Edge := (edges ((R : ℤ) + 1)).filter fun e => rho (etail e) ≤ 4 ∧ rho (ehead e) ≤ 4
  let K : ℕ := Nat.log 2 R
  have hcov : ∀ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e ≠ 0 →
      e ∈ core ∨ ∃ j ∈ Icc 2 K, e ∈ annEdges (2 ^ j) R := by
    intro e he hne
    have hy : 0 ≤ e.2.2 := by
      rcases e with ⟨b, x, y⟩
      simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc] at he
      rcases he with ⟨_, _, hy'⟩ | ⟨_, _, hy'⟩ <;> omega
    have hstep := rho_step_le_one e hy
    have hmem : etail e ∈ box R ∨ ehead e ∈ box R := by
      by_contra hno; push_neg at hno
      apply hne; rw [rgrad_eq_sub, GR_off hno.1, GR_off hno.2, sub_self]
    by_cases h4 : rho (etail e) ≤ 4 ∧ rho (ehead e) ≤ 4
    · exact Or.inl (mem_filter.mpr ⟨he, h4⟩)
    · right
      have hge4 : ∃ p, p ∈ box R ∧ 4 ≤ rho p ∧ (p = etail e ∨ p = ehead e) := by
        rw [abs_le] at hstep
        rcases hmem with hm | hm
        · refine ⟨etail e, hm, ?_, Or.inl rfl⟩
          by_contra hlt; push_neg at hlt
          have h1 : (rho (etail e) : ℝ) ≤ 3 := by exact_mod_cast (by omega : rho (etail e) ≤ 3)
          have h2 : (rho (ehead e) : ℝ) ≤ 4 := by linarith
          exact h4 ⟨by omega, by exact_mod_cast h2⟩
        · refine ⟨ehead e, hm, ?_, Or.inr rfl⟩
          by_contra hlt; push_neg at hlt
          have h1 : (rho (ehead e) : ℝ) ≤ 3 := by exact_mod_cast (by omega : rho (ehead e) ≤ 3)
          have h2 : (rho (etail e) : ℝ) ≤ 4 := by linarith
          exact h4 ⟨by exact_mod_cast h2, by omega⟩
      obtain ⟨p, hp, h4p, hp_eq⟩ := hge4
      have hpR : rho p ≤ R := by
        rcases p with ⟨x, y⟩; simp only [box, mem_product, mem_Icc] at hp; simp only [rho]; omega
      let j := Nat.log 2 (rho p)
      have hj2 : 2 ≤ j := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by norm_num; exact h4p)
      have hjK : j ≤ K := Nat.log_mono_right hpR
      have hlo : 2 ^ j ≤ rho p := Nat.pow_log_le_self 2 (by omega)
      have hhi : rho p ≤ 2 * 2 ^ j := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (rho p)
        rw [pow_succ'] at this; omega
      refine ⟨j, mem_Icc.mpr ⟨hj2, hjK⟩, mem_filter.mpr ⟨he, ?_⟩⟩
      rcases hp_eq with rfl | rfl
      · exact Or.inl ⟨hp, hlo, hhi⟩
      · exact Or.inr ⟨hp, hlo, hhi⟩
  have hsum_cov : ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e| ≤
      (∑ e ∈ core, |rgrad (GR R) e|) + ∑ j ∈ Icc 2 K, ∑ e ∈ annEdges (2 ^ j) R, |rgrad (GR R) e| := by
    let U : Finset Edge := core ∪ (Icc 2 K).biUnion (fun j => annEdges (2 ^ j) R)
    have hsub : ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e| ≤ ∑ e ∈ U, |rgrad (GR R) e| := by
      calc ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e|
          = ∑ e ∈ (edges ((R : ℤ) + 1)).filter (fun e => rgrad (GR R) e ≠ 0), |rgrad (GR R) e| := by
            symm; apply Finset.sum_subset (filter_subset _ _)
            intro e he hne; simp only [mem_filter, not_and, not_not] at hne; simp [hne he]
        _ ≤ ∑ e ∈ U, |rgrad (GR R) e| := by
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
            intro e he; simp only [mem_filter] at he
            rcases hcov e he.1 he.2 with hc | ⟨j, hj, ha⟩
            · exact mem_union_left _ hc
            · exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, ha⟩)
    have hU : ∑ e ∈ U, |rgrad (GR R) e| ≤
        (∑ e ∈ core, |rgrad (GR R) e|) + ∑ j ∈ Icc 2 K, ∑ e ∈ annEdges (2 ^ j) R, |rgrad (GR R) e| :=
      (Finset.sum_union_le (fun _ _ => abs_nonneg _)).trans
        (add_le_add_left (Finset.sum_biUnion_le) _)
    exact hsub.trans hU
  have hcore : ∑ e ∈ core, |rgrad (GR R) e| ≤ 1000 := by
    have hcard : core.card ≤ 120 := by
      have hsub : core ⊆ edges 5 := by
        intro e he; simp only [core, mem_filter] at he
        rcases e with ⟨b, x, y⟩
        have h1 := he.2.1; have h2 := he.2.2
        have hy : 0 ≤ y := by
          simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc] at he
          rcases he.1 with ⟨_, _, hy'⟩ | ⟨_, _, hy'⟩ <;> omega
        cases b <;> simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
          etail, ehead, rho] at h1 h2 ⊢ <;> omega
      calc core.card ≤ (edges 5).card := Finset.card_le_card hsub
        _ = 120 := by decide
    have hpt : ∀ e ∈ core, |rgrad (GR R) e| ≤ 4 := by
      intro e _
      have hb : ∀ p : Pt, 0 ≤ GR R p ∧ GR R p ≤ 4 := fun p => by
        by_cases hy : 1 ≤ p.2
        · refine ⟨GR_nonneg R p, (GR_le_y hy).trans ?_⟩
          have : (1 : ℝ) ≤ p.2 := by exact_mod_cast hy
          exact div_le_self (by norm_num) this
        · rw [GR_off (by simp [box]; omega)]; exact ⟨le_rfl, by norm_num⟩
      have a := hb (etail e); have b := hb (ehead e)
      rw [rgrad_eq_sub, abs_le]; constructor <;> linarith
    calc ∑ e ∈ core, |rgrad (GR R) e|
        ≤ ∑ _e ∈ core, (4 : ℝ) := Finset.sum_le_sum hpt
      _ = (core.card : ℝ) * 4 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 120 * 4 := by gcongr; exact_mod_cast hcard
      _ ≤ 1000 := by norm_num
  have hann : ∑ j ∈ Icc 2 K, ∑ e ∈ annEdges (2 ^ j) R, |rgrad (GR R) e| ≤
      ((Icc 2 K).card : ℝ) * 8000 := by
    calc _ ≤ ∑ _j ∈ Icc 2 K, (8000 : ℝ) := Finset.sum_le_sum fun j hj =>
            GR_annulus_l1 (by
              simp only [mem_Icc] at hj
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1)
      _ = ((Icc 2 K).card : ℝ) * 8000 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hK_le : ((Icc 2 K).card : ℝ) ≤ Real.log ((R : ℝ) + 2) / Real.log 2 := by
    have hc : (Icc 2 K).card ≤ K := by rw [Nat.card_Icc]; omega
    have hpow : (2 : ℝ) ^ K ≤ (R : ℝ) + 2 := by
      have : 2 ^ K ≤ R := Nat.pow_log_le_self 2 (by omega)
      have : (2 ^ K : ℝ) ≤ (R : ℝ) := by exact_mod_cast this
      linarith
    have hlog : (K : ℝ) * Real.log 2 ≤ Real.log ((R : ℝ) + 2) := by
      calc (K : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ K) := (Real.log_pow 2 K).symm
        _ ≤ Real.log ((R : ℝ) + 2) := Real.log_le_log (by positivity) hpow
    calc ((Icc 2 K).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hc
      _ ≤ Real.log ((R : ℝ) + 2) / Real.log 2 := by
          rw [le_div_iff₀ (Real.log_pos (by norm_num))]; exact hlog
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog3 : (1 : ℝ) < Real.log ((R : ℝ) + 2) := by
    have h3 : (3 : ℝ) ≤ (R : ℝ) + 2 := by have : (1 : ℝ) ≤ R := by exact_mod_cast hR; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
      _ ≤ Real.log ((R : ℝ) + 2) := Real.log_le_log (by norm_num) h3
  have hdiv_le : Real.log ((R : ℝ) + 2) / Real.log 2 ≤ 2 * Real.log ((R : ℝ) + 2) := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
  nlinarith [hsum_cov, hcore, hann, hK_le, hdiv_le, hlog3]

/-! ## Infinite half-plane Green's function `Ginf` and comparison with `GR R` -/

/-- Fourier kernel `λ(t) = 2 - cos t - √((2 - cos t)² - 1)`. -/
def lam (t : ℝ) : ℝ := 2 - Real.cos t - Real.sqrt ((2 - Real.cos t) ^ 2 - 1)

lemma lam_bounds (t : ℝ) : 0 < lam t ∧ lam t ≤ 1 := by
  have hc : -1 ≤ Real.cos t ∧ Real.cos t ≤ 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  set u : ℝ := 2 - Real.cos t
  have hu : 1 ≤ u ∧ u ≤ 3 := ⟨by linarith, by linarith⟩
  have hsq : Real.sqrt (u ^ 2 - 1) ≥ 0 := Real.sqrt_nonneg _
  have hprod : (u - Real.sqrt (u ^ 2 - 1)) * (u + Real.sqrt (u ^ 2 - 1)) = 1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 - 1 by nlinarith)]
  constructor
  · change 0 < u - Real.sqrt (u ^ 2 - 1); nlinarith
  · change u - Real.sqrt (u ^ 2 - 1) ≤ 1; nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 - 1 by nlinarith)]

lemma lam_quad (t : ℝ) : 2 * (2 - Real.cos t) * lam t - (lam t) ^ 2 - 1 = 0 := by
  unfold lam
  set u : ℝ := 2 - Real.cos t
  have h : 0 ≤ u ^ 2 - 1 := by nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
  nlinarith [Real.sq_sqrt h]

/-- Infinite upper half-plane discrete Green's function with pole at `(0, 1)`. -/
def Ginf (p : Pt) : ℝ :=
  if p.2 ≤ 0 then 0
  else (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ p.2.toNat * Real.cos (p.1 * t)

lemma Ginf_zero {p : Pt} (hp : p.2 ≤ 0) : Ginf p = 0 := by simp [Ginf, hp]

lemma Ginf_row1 (m : ℤ) : Ginf (m, 1) = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, lam t * Real.cos (m * t) := by
  simp [Ginf, show (1 : ℤ).toNat = 1 by rfl]

lemma Ginf_lap {p : Pt} (hp : 1 ≤ p.2) :
    lap Ginf p = if p = (0, 1) then 1 else 0 := by
  rcases p with ⟨x, y⟩
  have hcont : ∀ n : ℕ, Continuous (fun t => (lam t) ^ n * Real.cos ((x : ℝ) * t)) := by
    intro n; unfold lam; fun_prop
  have hint : ∀ (n : ℕ) (k : ℤ), IntervalIntegrable (fun t => (lam t) ^ n * Real.cos ((k : ℝ) * t)) MeasureTheory.volume 0 Real.pi :=
    fun n k => (by unfold lam; fun_prop : Continuous _).intervalIntegrable _ _
  have hcos_sum : ∀ t : ℝ, Real.cos (((x + 1 : ℤ) : ℝ) * t) + Real.cos (((x - 1 : ℤ) : ℝ) * t) =
      2 * Real.cos t * Real.cos ((x : ℝ) * t) := by
    intro t
    have e1 : ((x + 1 : ℤ) : ℝ) * t = (x : ℝ) * t + t := by push_cast; ring
    have e2 : ((x - 1 : ℤ) : ℝ) * t = (x : ℝ) * t - t := by push_cast; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
  have hcomb_eq : ∀ n : ℕ,
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
        (4 * (lam t) ^ (n + 1) * Real.cos (x * t) -
         (lam t) ^ (n + 1) * Real.cos (((x + 1 : ℤ) : ℝ) * t) -
         (lam t) ^ (n + 1) * Real.cos (((x - 1 : ℤ) : ℝ) * t) -
         (lam t) ^ (n + 2) * Real.cos (x * t) -
         (lam t) ^ n * Real.cos (x * t)) = 0 := by
    intro n
    have hz : ∀ t : ℝ,
        4 * (lam t) ^ (n + 1) * Real.cos (x * t) -
        (lam t) ^ (n + 1) * Real.cos (((x + 1 : ℤ) : ℝ) * t) -
        (lam t) ^ (n + 1) * Real.cos (((x - 1 : ℤ) : ℝ) * t) -
        (lam t) ^ (n + 2) * Real.cos (x * t) -
        (lam t) ^ n * Real.cos (x * t) = 0 := by
      intro t
      linear_combination -(lam t) ^ (n + 1) * hcos_sum t + (lam t) ^ n * Real.cos (x * t) * lam_quad t
    simp_rw [hz]; simp
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y - 1 by omega)
  have hy_eq : y = (n : ℤ) + 1 := by omega
  subst hy_eq
  unfold lap
  have hG : ∀ (a : ℤ) (k : ℕ), Ginf (a, (k : ℤ) + 1) =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (k + 1) * Real.cos (a * t) := by
    intro a k; unfold Ginf
    rw [if_neg (by omega)]
    congr 1; ext t; congr 2; omega
  have he1 := hG x n
  have he2 := hG (x + 1) n
  have he3 := hG (x - 1) n
  have he4 : Ginf (x, (n : ℤ) + 1 + 1) = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 2) * Real.cos (x * t) := by
    simpa [add_assoc] using hG x (n + 1)
  rw [he1, he2, he3, he4]
  have hlow : Ginf (x, (n : ℤ) + 1 - 1) =
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ n * Real.cos (x * t) -
      (if n = 0 ∧ x = 0 then 1 else 0) := by
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, sub_self, Ginf_zero le_rfl, pow_zero, one_mul, true_and]
      by_cases hx0 : x = 0
      · subst hx0; simp [Real.pi_ne_zero]
      · rw [if_neg hx0, sub_zero]
        have hx0' : (x : ℝ) ≠ 0 := by exact_mod_cast hx0
        have hint0 : ∫ t in (0 : ℝ)..Real.pi, Real.cos ((x : ℝ) * t) =
            (Real.sin ((x : ℝ) * Real.pi) - Real.sin ((x : ℝ) * 0)) / (x : ℝ) := by
          have := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) hx0'
          simp only [smul_eq_mul, integral_cos] at this
          rw [this]; ring
        rw [hint0, Real.sin_int_mul_pi, mul_zero, Real.sin_zero, sub_self, zero_div, mul_zero]
    | succ k =>
      have hk := hG x k
      push_cast at hk ⊢
      rw [show (k : ℤ) + 1 + 1 - 1 = (k : ℤ) + 1 by omega, hk]
      simp
  rw [hlow]
  have hfull :
      4 * ((1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 1) * Real.cos (x * t)) -
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 1) * Real.cos (((x + 1 : ℤ) : ℝ) * t) -
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 1) * Real.cos (((x - 1 : ℤ) : ℝ) * t) -
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ (n + 2) * Real.cos (x * t) -
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, (lam t) ^ n * Real.cos (x * t) = 0 := by
    rw [← mul_assoc, show 4 * (1 / Real.pi) = (1 / Real.pi) * 4 by ring, mul_assoc,
      ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hint (n + 1) x).const_mul 4) (hint (n + 1) (x + 1)),
      ← intervalIntegral.integral_sub (((hint (n + 1) x).const_mul 4).sub (hint (n + 1) (x + 1))) (hint (n + 1) (x - 1)),
      ← intervalIntegral.integral_sub ((((hint (n + 1) x).const_mul 4).sub (hint (n + 1) (x + 1))).sub (hint (n + 1) (x - 1))) (hint (n + 2) x),
      ← intervalIntegral.integral_sub (((((hint (n + 1) x).const_mul 4).sub (hint (n + 1) (x + 1))).sub (hint (n + 1) (x - 1))).sub (hint (n + 2) x)) (hint n x)]
    convert hcomb_eq n using 2; ext t; ring
  have hcond : (if (x, (n : ℤ) + 1) = (0, 1) then (1 : ℝ) else 0) = if n = 0 ∧ x = 0 then 1 else 0 := by
    simp [Prod.ext_iff, and_comm]
  rw [hcond]; linarith

/-- Elementary decay `λ(t) ≤ exp(-t / (2π))` for `t ∈ [0, π]`. -/
lemma lam_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    lam t ≤ Real.exp (-t / (2 * Real.pi)) := by
  have hc : Real.cos t ≤ 1 := Real.cos_le_one t
  have hcm : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  set u : ℝ := 2 - Real.cos t
  have hprod : lam t * (u + Real.sqrt (u ^ 2 - 1)) = 1 := by
    unfold lam; nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 - 1 by nlinarith)]
  have h1mc : 2 * (t / Real.pi) ^ 2 ≤ 1 - Real.cos t := by
    have hs := Real.mul_le_sin (show 0 ≤ t / 2 by linarith) (show t / 2 ≤ Real.pi / 2 by linarith)
    have hcos : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      rw [this, Real.cos_sq']; ring
    rw [hcos]; nlinarith
  have hsq_ge : 2 * t / Real.pi ≤ Real.sqrt (u ^ 2 - 1) := by
    have hfac : u ^ 2 - 1 = (1 - Real.cos t) * (3 - Real.cos t) := by dsimp [u]; ring
    rw [hfac]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hexp_le : Real.exp (t / (2 * Real.pi)) ≤ 1 + 2 * t / Real.pi := by
    set s : ℝ := t / (2 * Real.pi)
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 / 2 := by dsimp [s]; rw [div_le_iff₀ (by positivity)]; linarith
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt (fun w => 1 + 4 * w - Real.exp w) (4 - Real.exp x) x := fun x _ =>
      (((hasDerivAt_id x).const_mul 4).const_add 1).sub (Real.hasDerivAt_exp x)
    have hmono : MonotoneOn (fun w => 1 + 4 * w - Real.exp w) (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x (interior_subset hx)).deriv]
          have ⟨_, hx1⟩ := interior_subset hx
          have : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          linarith [Real.exp_one_lt_d9])
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs1⟩ hs0
    simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at this
    dsimp [s] at this; ring_nf at this ⊢; linarith
  have hden : Real.exp (t / (2 * Real.pi)) ≤ u + Real.sqrt (u ^ 2 - 1) := by linarith
  have heq : Real.exp (-t / (2 * Real.pi)) = (Real.exp (t / (2 * Real.pi)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [heq]
  have hpos := Real.exp_pos (t / (2 * Real.pi))
  have hden_pos : 0 < u + Real.sqrt (u ^ 2 - 1) := lt_of_lt_of_le hpos hden
  calc lam t = (u + Real.sqrt (u ^ 2 - 1))⁻¹ := by
        field_simp [hden_pos.ne'] at hprod ⊢; linarith
    _ ≤ (Real.exp (t / (2 * Real.pi)))⁻¹ := inv_anti₀ hpos hden

/-- Decay of `Ginf` in `y`: `|Ginf (x, y)| ≤ 2 / y`. -/
lemma Ginf_le_y {x y : ℤ} (hy : 1 ≤ y) : |Ginf (x, y)| ≤ 2 / (y : ℝ) := by
  unfold Ginf; rw [if_neg (by omega)]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have hbound : |∫ t in (0 : ℝ)..Real.pi, (lam t) ^ y.toNat * Real.cos (x * t)| ≤
      ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) / (2 * Real.pi) * t) := by
    calc |∫ t in (0 : ℝ)..Real.pi, (lam t) ^ y.toNat * Real.cos (x * t)|
        ≤ ∫ t in (0 : ℝ)..Real.pi, |(lam t) ^ y.toNat * Real.cos (x * t)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) / (2 * Real.pi) * t) := by
          apply intervalIntegral.integral_mono_on Real.pi_pos.le
            ((by unfold lam; fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
          intro t ⟨ht0, ht1⟩
          have hl := lam_bounds t
          rw [abs_mul, abs_of_nonneg (pow_nonneg hl.1.le _)]
          calc (lam t) ^ y.toNat * |Real.cos (x * t)|
              ≤ (lam t) ^ y.toNat * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hl.1.le _)
            _ = (lam t) ^ y.toNat := mul_one _
            _ ≤ (Real.exp (-t / (2 * Real.pi))) ^ y.toNat := pow_le_pow_left₀ hl.1.le (lam_le_exp ht0 ht1) _
            _ = Real.exp (-(y : ℝ) / (2 * Real.pi) * t) := by
                rw [← Real.exp_nat_mul]
                have hyt : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
                rw [hyt]; congr 1; ring
  have hcomp : ∫ t in (0 : ℝ)..Real.pi, Real.exp (-(y : ℝ) / (2 * Real.pi) * t) ≤
      2 * Real.pi / (y : ℝ) := by
    set c : ℝ := -(y : ℝ) / (2 * Real.pi)
    have hc_ne : c ≠ 0 := by dsimp [c]; have : (1 : ℝ) ≤ y := by exact_mod_cast hy; positivity
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi) (f := Real.exp) hc_ne
    simp only [smul_eq_mul, integral_exp, mul_zero, Real.exp_zero] at h1
    have hval : ∫ t in (0 : ℝ)..Real.pi, Real.exp (c * t) = (Real.exp (c * Real.pi) - 1) / c := by
      rw [h1]; ring
    rw [hval]
    have hcp : c * Real.pi = -(y : ℝ) / 2 := by dsimp [c]; field_simp [Real.pi_ne_zero]
    rw [hcp]
    have he_pos : 0 < Real.exp (-(y : ℝ) / 2) := Real.exp_pos _
    have hinv : (Real.exp (-(y : ℝ) / 2) - 1) / c = (2 * Real.pi / (y : ℝ)) * (1 - Real.exp (-(y : ℝ) / 2)) := by
      dsimp [c]; field_simp [Real.pi_ne_zero]; ring
    rw [hinv]
    nlinarith [show 0 < 2 * Real.pi / (y : ℝ) by positivity]
  calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * (2 * Real.pi / (y : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound.trans hcomp) (by positivity)
    _ = 2 / (y : ℝ) := by field_simp [Real.pi_ne_zero]

/-- Decay of `Ginf` in `x`: `|Ginf (x, y)| ≤ 1 / |x|` for `x ≠ 0, y ≥ 1`. -/
lemma Ginf_le_x {x y : ℤ} (hx : x ≠ 0) (hy : 1 ≤ y) : |Ginf (x, y)| ≤ 1 / |(x : ℝ)| := by
  unfold Ginf; rw [if_neg (by omega)]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  set n : ℕ := y.toNat
  set ε : ℝ := min Real.pi (1 / |(x : ℝ)|)
  have hε0 : 0 < ε := lt_min Real.pi_pos (by positivity)
  have hεpi : ε ≤ Real.pi := min_le_left _ _
  have hεx : ε ≤ 1 / |(x : ℝ)| := min_le_right _ _
  have hint_full : ∀ a b : ℝ, IntervalIntegrable (fun t => (lam t) ^ n * Real.cos (x * t)) MeasureTheory.volume a b :=
    fun a b => (by unfold lam; fun_prop : Continuous _).intervalIntegrable a b
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hint_full 0 ε) (hint_full ε Real.pi)).symm
  rw [hsplit]
  have hpart1 : |∫ t in (0 : ℝ)..ε, (lam t) ^ n * Real.cos (x * t)| ≤ 1 / |(x : ℝ)| := by
    calc |∫ t in (0 : ℝ)..ε, (lam t) ^ n * Real.cos (x * t)|
        ≤ ∫ t in (0 : ℝ)..ε, |(lam t) ^ n * Real.cos (x * t)| :=
          intervalIntegral.abs_integral_le_integral_abs hε0.le
      _ ≤ ∫ _t in (0 : ℝ)..ε, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on hε0.le
            ((by unfold lam; fun_prop : Continuous _).intervalIntegrable _ _)
            (intervalIntegrable_const)
          intro t _
          have hl := lam_bounds t
          rw [abs_mul, abs_of_nonneg (pow_nonneg hl.1.le _)]
          nlinarith [pow_le_one₀ hl.1.le hl.2 (n := n), Real.abs_cos_le_one ((x : ℝ) * t)]
      _ = ε := by simp
      _ ≤ 1 / |(x : ℝ)| := hεx
  have hpart2 : |∫ t in ε..Real.pi, (lam t) ^ n * Real.cos (x * t)| ≤ 2 / |(x : ℝ)| := by
    by_cases hεeq : ε = Real.pi
    · rw [hεeq, intervalIntegral.integral_same, abs_zero]; positivity
    · have hεlt : ε < Real.pi := lt_of_le_of_ne hεpi hεeq
      have hlam_deriv : ∀ t ∈ Set.uIcc ε Real.pi,
          HasDerivAt lam (-Real.sin t * lam t / Real.sqrt ((2 - Real.cos t) ^ 2 - 1)) t := by
        intro t ht
        rw [Set.uIcc_of_le hεlt.le] at ht
        have hc : Real.cos t < 1 := by
          have : t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨lt_of_lt_of_le hε0 ht.1, by linarith [ht.2, Real.pi_pos]⟩
          exact Real.cos_lt_one_of_mem_Ioo this
        have hpos : 0 < (2 - Real.cos t) ^ 2 - 1 := by nlinarith [Real.neg_one_le_cos t]
        have hd_u : HasDerivAt (fun s => 2 - Real.cos s) (Real.sin t) t := by
          simpa using (Real.hasDerivAt_cos t).const_sub 2
        have hd_rad : HasDerivAt (fun s => (2 - Real.cos s) ^ 2 - 1) (2 * (2 - Real.cos t) * Real.sin t) t := by
          simpa [pow_one] using (hd_u.pow 2).sub_const 1
        have hd_sq := hd_rad.sqrt hpos.ne'
        have hd := hd_u.sub hd_sq
        convert hd using 1
        have hsqrt_ne : Real.sqrt ((2 - Real.cos t) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        unfold lam; field_simp [hsqrt_ne]; ring
      let u := fun t => (lam t) ^ n
      let u' := fun t => (n : ℝ) * (lam t) ^ (n - 1) * (-Real.sin t * lam t / Real.sqrt ((2 - Real.cos t) ^ 2 - 1))
      let v := fun t => Real.sin ((x : ℝ) * t) / (x : ℝ)
      let v' := fun t => Real.cos ((x : ℝ) * t)
      have hx_ne : (x : ℝ) ≠ 0 := by exact_mod_cast hx
      have hu : ∀ t ∈ Set.uIcc ε Real.pi, HasDerivAt u (u' t) t := fun t ht => (hlam_deriv t ht).pow n
      have hv : ∀ t ∈ Set.uIcc ε Real.pi, HasDerivAt v (v' t) t := fun t _ => by
        have h1 := ((hasDerivAt_id t).const_mul (x : ℝ)).sin.div_const (x : ℝ)
        convert h1 using 1; dsimp [v']; field_simp [hx_ne]
      have hu'_int : IntervalIntegrable u' MeasureTheory.volume ε Real.pi := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hεlt.le]
        intro t ht
        have hc : Real.cos t < 1 := Real.cos_lt_one_of_mem_Ioo ⟨lt_of_lt_of_le hε0 ht.1, by linarith [ht.2, Real.pi_pos]⟩
        have hpos : 0 < (2 - Real.cos t) ^ 2 - 1 := by nlinarith [Real.neg_one_le_cos t]
        have hcont : ContinuousAt u' t := by
          dsimp [u']; unfold lam
          have hsq : Real.sqrt ((2 - Real.cos t) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          fun_prop (disch := exact hsq)
        exact hcont.continuousWithinAt
      have hv'_int : IntervalIntegrable v' MeasureTheory.volume ε Real.pi :=
        (by dsimp [v']; fun_prop : Continuous _).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
      change ∫ t in ε..Real.pi, u t * v' t = _ at hibp
      rw [hibp]
      have hsin_pi : v Real.pi = 0 := by dsimp [v]; rw [Real.sin_int_mul_pi, zero_div]
      rw [hsin_pi, mul_zero, zero_sub]
      have hu'_nonpos : ∀ t ∈ Set.Icc ε Real.pi, u' t ≤ 0 := by
        intro t ht; dsimp [u']
        have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (le_trans hε0.le ht.1) ht.2
        have hl := (lam_bounds t).1.le
        have hsq : 0 ≤ Real.sqrt ((2 - Real.cos t) ^ 2 - 1) := Real.sqrt_nonneg _
        have hnum : -Real.sin t * lam t ≤ 0 := by nlinarith
        have hdiv : -Real.sin t * lam t / Real.sqrt ((2 - Real.cos t) ^ 2 - 1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum hsq
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiv
      have hterm1 : |u ε * v ε| ≤ 1 / |(x : ℝ)| := by
        dsimp [u, v]; rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg (lam_bounds ε).1.le _)]
        have hp1 : (lam ε) ^ n ≤ 1 := pow_le_one₀ (lam_bounds ε).1.le (lam_bounds ε).2
        calc (lam ε) ^ n * (|Real.sin (x * ε)| / |(x : ℝ)|)
            ≤ 1 * (1 / |(x : ℝ)|) := by
              apply mul_le_mul hp1 (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
                (by positivity) (by norm_num)
          _ = 1 / |(x : ℝ)| := one_mul _
      have hterm2 : |∫ t in ε..Real.pi, u' t * v t| ≤ 1 / |(x : ℝ)| := by
        calc |∫ t in ε..Real.pi, u' t * v t|
            ≤ ∫ t in ε..Real.pi, |u' t * v t| := intervalIntegral.abs_integral_le_integral_abs hεlt.le
          _ ≤ ∫ t in ε..Real.pi, (-u' t) / |(x : ℝ)| := by
              apply intervalIntegral.integral_mono_on hεlt.le
                ((hu'_int.mul_continuousOn (by dsimp [v]; fun_prop : Continuous v).continuousOn).abs)
                (hu'_int.neg.div_const _)
              intro t ht
              have hnp := hu'_nonpos t ht
              dsimp [v]; rw [abs_mul, abs_of_nonpos hnp, abs_div]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) (by linarith) |>.trans_eq (by ring)
          _ = (∫ t in ε..Real.pi, (-u' t)) / |(x : ℝ)| := intervalIntegral.integral_div _ _
          _ = (u ε - u Real.pi) / |(x : ℝ)| := by
              congr 1
              rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hu hu'_int]
              ring
          _ ≤ 1 / |(x : ℝ)| := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have h1 := (lam_bounds ε).2
              have h2 := (lam_bounds Real.pi).1.le
              dsimp [u]
              linarith [pow_le_one₀ (lam_bounds ε).1.le h1 (n := n), pow_nonneg h2 n]
      calc |- (u ε * v ε) - ∫ t in ε..Real.pi, u' t * v t|
          ≤ |u ε * v ε| + |∫ t in ε..Real.pi, u' t * v t| := by
            have := abs_add_le (-(u ε * v ε)) (-(∫ t in ε..Real.pi, u' t * v t))
            simpa [sub_eq_add_neg, abs_neg] using this
        _ ≤ 1 / |(x : ℝ)| + 1 / |(x : ℝ)| := add_le_add hterm1 hterm2
        _ = 2 / |(x : ℝ)| := by ring
  have hsum := (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
  calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * (3 / |(x : ℝ)|) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1 / |(x : ℝ)| := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_gt_three, abs_pos.mpr (by exact_mod_cast hx : (x : ℝ) ≠ 0)]

/-- Combined inverse-distance bound on `Ginf`: `|Ginf (x, y)| ≤ 2 / max |x| y`. -/
theorem Ginf_le_inv {x y : ℤ} (hy : 1 ≤ y) :
    |Ginf (x, y)| ≤ 2 / max |(x : ℝ)| (y : ℝ) := by
  by_cases h : |(x : ℝ)| ≤ (y : ℝ)
  · rw [max_eq_right h]; exact Ginf_le_y hy
  · push_neg at h; rw [max_eq_left h.le]
    have hx : x ≠ 0 := by intro hz; subst hz; simp at h; have : (1 : ℝ) ≤ y := by exact_mod_cast hy; linarith
    exact (Ginf_le_x hx hy).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- Exact comparison between `Ginf (0, 1) = q 0` and finite rectangle `GR R (0, 1)`. -/
theorem Ginf_sub_GR {R : ℕ} (hR : 1 ≤ R) :
    |Ginf (0, 1) - GR R (0, 1)| ≤ 20480 / ((R : ℝ) + 1) ^ 2 := by
  have hrepr := green_repr hR (f := Ginf) (fun x => Ginf_zero le_rfl)
  have hsum_lap : ∑ v ∈ box R, GR R v * lap Ginf v = GR R (0, 1) := by
    have hcongr : ∑ v ∈ box R, GR R v * lap Ginf v =
        ∑ v ∈ box R, if v = (0, 1) then GR R (0, 1) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hy : 1 ≤ v.2 := (mem_Icc.mp (mem_product.mp hv).2).1
      rw [Ginf_lap hy]; by_cases he : v = (0, 1) <;> simp [he]
    rw [hcongr, Finset.sum_ite_eq']
    simp [show ((0 : ℤ), (1 : ℤ)) ∈ box R by simp [box]; omega]
  rw [hsum_lap] at hrepr
  have hdiff : Ginf (0, 1) - GR R (0, 1) = ∑ w ∈ outerPlus R, Ginf w * pR R w := by linarith
  rw [hdiff]
  have hcard : (outerPlus R).card ≤ 5 * (R + 1) := by
    have c1 : ((Icc (-(R : ℤ)) R).image (fun x => (x, (R : ℤ) + 1))).card ≤ 2 * R + 1 :=
      card_image_le.trans (by simp [Int.card_Icc]; omega)
    have c2 : ((Icc (1 : ℤ) R).image (fun y => ((R : ℤ) + 1, y))).card ≤ R :=
      card_image_le.trans (by simp [Int.card_Icc]; omega)
    have c3 : ((Icc (1 : ℤ) R).image (fun y => (-(R : ℤ) - 1, y))).card ≤ R :=
      card_image_le.trans (by simp [Int.card_Icc]; omega)
    unfold outerPlus
    calc _ ≤ _ + _ := card_union_le _ _
      _ ≤ _ + (_ + _) := add_le_add_left (card_union_le _ _) _
      _ ≤ (2 * R + 1) + (R + R) := by omega
      _ ≤ 5 * (R + 1) := by omega
  have hpt : ∀ w ∈ outerPlus R, |Ginf w * pR R w| ≤ 4096 / ((R : ℝ) + 1) ^ 3 := by
    intro w hw
    have ⟨hy, hmax, hy_le⟩ : 1 ≤ w.2 ∧ (R : ℝ) + 1 ≤ max |(w.1 : ℝ)| (w.2 : ℝ) ∧ (w.2 : ℝ) ≤ (R : ℝ) + 1 := by
      simp only [outerPlus, mem_union, mem_image, mem_Icc] at hw
      rcases hw with ⟨x, _, rfl⟩ | (⟨y, hy', rfl⟩ | ⟨y, hy', rfl⟩)
      · exact ⟨by omega, le_max_of_le_right (by push_cast; rfl), by push_cast; rfl⟩
      · exact ⟨hy'.1, le_max_of_le_left (by push_cast; rw [abs_of_nonneg (by positivity)]), by exact_mod_cast (by omega : y ≤ (R : ℤ) + 1)⟩
      · exact ⟨hy'.1, le_max_of_le_left (by push_cast; rw [abs_of_nonpos (by linarith)]; linarith), by exact_mod_cast (by omega : y ≤ (R : ℤ) + 1)⟩
    rw [abs_mul, abs_of_nonneg (pR_nonneg R w)]
    have hG : |Ginf w| ≤ 2 / ((R : ℝ) + 1) :=
      (Ginf_le_inv hy).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmax)
    have hP : pR R w ≤ 2048 * ((R : ℝ) + 1) / ((R : ℝ) + 1) ^ 3 :=
      (pR_le hR hw).trans (by gcongr)
    calc |Ginf w| * pR R w
        ≤ (2 / ((R : ℝ) + 1)) * (2048 * ((R : ℝ) + 1) / ((R : ℝ) + 1) ^ 3) :=
          mul_le_mul hG hP (pR_nonneg R w) (by positivity)
      _ = 4096 / ((R : ℝ) + 1) ^ 3 := by
          have : (R : ℝ) + 1 ≠ 0 := by positivity
          field_simp [this]; ring
  calc |∑ w ∈ outerPlus R, Ginf w * pR R w|
      ≤ ∑ w ∈ outerPlus R, |Ginf w * pR R w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ outerPlus R, (4096 / ((R : ℝ) + 1) ^ 3) := Finset.sum_le_sum hpt
    _ = ((outerPlus R).card : ℝ) * (4096 / ((R : ℝ) + 1) ^ 3) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * ((R : ℝ) + 1)) * (4096 / ((R : ℝ) + 1) ^ 3) := by
        gcongr; exact_mod_cast hcard
    _ = 20480 / ((R : ℝ) + 1) ^ 2 := by
        have : (R : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]; ring

end RotorLog
end
