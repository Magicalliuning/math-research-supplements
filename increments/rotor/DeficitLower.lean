import Capacity

/-!
# Exact two-sided linear order `D(n) = Θ(n)` for Ho2ru's energy deficit and submodular binary layers

We prove unconditionally:
1. `energyDeficit_lower`: `n / 10^11 ≤ n^2 * q(0) - (E_n - n)` for all `n ≥ 1`, via finite
   Parseval (`sine_orth`) on the vertical gradient of `GR M` combined with the pointwise integer
   rounding bound `|a| ≤ 1/2 → a^2 ≤ (z - a)^2`.
2. `energyDeficit_theta`: exact two-sided linear asymptotic order `c₁ n ≤ D(n) ≤ c₂ n`.
3. `capacity_submodular` & `capacity_binary_step`: submodularity of discrete Dirichlet energy
   and existence of consecutive integer capacity minimizers differing by a `{0, 1}`-valued layer
   `0 ≤ v' - u' ≤ 1` everywhere on `ℤ × ℤ`.
-/

noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155

/-- Pointwise integer rounding lower bound: if `|a| ≤ 1/2`, then `a^2 ≤ (z - a)^2` for all `z : ℤ`. -/
lemma sq_sub_int_ge (z : ℤ) {a : ℝ} (ha : |a| ≤ 1 / 2) : a ^ 2 ≤ ((z : ℝ) - a) ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have htri : |(z : ℝ)| - |a| ≤ |(z : ℝ) - a| := by
      have h1 := abs_add_le ((z : ℝ) - a) a
      rw [sub_add_cancel] at h1
      linarith
    have hle : |a| ≤ |(z : ℝ) - a| := by linarith
    exact sq_le_sq.mpr hle

private lemma self_le_sinh' {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh t - 1) t :=
    fun t => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hm : Monotone (fun s => Real.sinh s - s) :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; linarith [Real.one_le_cosh t])
  have := hm hx
  simp only [Real.sinh_zero, sub_self] at this
  linarith

private lemma mu_le_two_theta {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) : mu θ ≤ 2 * θ := by
  have hs : Real.sinh (mu θ / 2) = Real.sin (θ / 2) := sinh_mu_half θ
  have hs_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hmu_nn : 0 ≤ mu θ := by
    have h := mu_ge h0 h1
    exact le_trans (by positivity) h
  have hs_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  have hch_le : Real.cosh (mu θ / 2) ≤ 2 := by
    have hsq : Real.cosh (mu θ / 2) ^ 2 = 1 + Real.sinh (mu θ / 2) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (mu θ / 2); linarith
    rw [hs] at hsq
    have h1' : Real.sin (θ / 2) ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one (θ / 2)]
    nlinarith [Real.cosh_pos (mu θ / 2)]
  have h2 : Real.sinh (mu θ) = 2 * Real.sinh (mu θ / 2) * Real.cosh (mu θ / 2) := by
    have h := Real.sinh_two_mul (mu θ / 2)
    rwa [show 2 * (mu θ / 2) = mu θ by ring] at h
  have hself := self_le_sinh' hmu_nn
  rw [h2, hs] at hself
  nlinarith only [hself, hs_nn, hs_le, hch_le]

/-- Upper bound on vertical difference of `GR M`: `|GR M (x, y) - GR M (x, y+1)| ≤ 512 / y^2`
for `|x| ≤ M` and `1 ≤ y < M`. -/
lemma GR_vdiff_le {M : ℕ} {x y : ℤ} (hx : -(M : ℤ) ≤ x ∧ x ≤ M) (hy1 : 1 ≤ y) (hyM : y + 1 ≤ M) :
    |GR M (x, y) - GR M (x, y + 1)| ≤ 512 / (y : ℝ) ^ 2 := by
  have hm1 : (x, y) ∈ box M := by simp [box]; omega
  have hm2 : (x, y + 1) ∈ box M := by simp [box]; omega
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  simp only [GR, hm1, hm2, if_true]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((M : ℝ) + 1))]
  have hsum : |∑ k ∈ Ico 1 (2 * M + 2),
      (Real.sin (Real.pi * k / (2 * M + 2 : ℕ) * (x + (M : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
        (Real.sinh (mu (Real.pi * k / (2 * M + 2 : ℕ)) * ((M : ℝ) + 1 - y)) /
          Real.sinh (mu (Real.pi * k / (2 * M + 2 : ℕ)) * ((M : ℝ) + 1))) -
       Real.sin (Real.pi * k / (2 * M + 2 : ℕ) * (x + (M : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
        (Real.sinh (mu (Real.pi * k / (2 * M + 2 : ℕ)) * ((M : ℝ) + 1 - ((y + 1 : ℤ) : ℝ))) /
          Real.sinh (mu (Real.pi * k / (2 * M + 2 : ℕ)) * ((M : ℝ) + 1))))| ≤
      ∑ k ∈ Ico 1 (2 * M + 2), (64 / (y : ℝ)) * Real.exp (-((y : ℝ) / (4 * ((M : ℝ) + 1))) * k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    simp only [mem_Ico] at hk
    set θ : ℝ := Real.pi * k / (2 * M + 2 : ℕ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ Real.pi := by
      have : (k : ℝ) ≤ 2 * M + 2 := by exact_mod_cast hk.2.le
      dsimp [θ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith only [this, Real.pi_pos]
    have hμ_ge : (k : ℝ) / (2 * (M : ℝ) + 2) ≤ mu θ := by
      have := mu_ge hθ0 hθ1
      have heq : θ / Real.pi = (k : ℝ) / (2 * (M : ℝ) + 2) := by
        dsimp [θ]; push_cast; field_simp [Real.pi_ne_zero]
      linarith
    have hμ_pos : 0 < mu θ := lt_of_lt_of_le (by positivity) hμ_ge
    have hμ_le : mu θ ≤ 4 * (k : ℝ) / ((M : ℝ) + 1) := by
      have h1 := mu_le_two_theta hθ0 hθ1
      have hθ_hi : θ ≤ 2 * (k : ℝ) / ((M : ℝ) + 1) := by
        dsimp [θ]; push_cast
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hkp : 0 < (k : ℝ) * ((M : ℝ) + 1) := mul_pos hk_pos hM_pos
        rw [div_le_div_iff₀ (by linarith only [hM_pos]) hM_pos]
        nlinarith only [hpi, hkp]
      linarith only [h1, hθ_hi, show 2 * (2 * (k : ℝ) / ((M : ℝ) + 1)) = 4 * (k : ℝ) / ((M : ℝ) + 1) by ring]
    have hsh_pos : 0 < Real.sinh (mu θ * ((M : ℝ) + 1)) := Real.sinh_pos_iff.mpr (by positivity)
    set A : ℝ := mu θ * ((M : ℝ) + 1 - (y : ℝ))
    have hA_ge_mu : mu θ ≤ A := by
      have hyM' : (y : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hyM
      dsimp [A]; nlinarith only [hμ_pos, hyM']
    have hsub_arg : mu θ * ((M : ℝ) + 1 - ((y + 1 : ℤ) : ℝ)) = A - mu θ := by
      dsimp [A]; push_cast; ring
    have hdiff_nn : 0 ≤ Real.sinh A - Real.sinh (A - mu θ) := by
      have := Real.sinh_strictMono.monotone (show A - mu θ ≤ A by linarith only [hμ_pos])
      linarith
    have hdiff_le : Real.sinh A - Real.sinh (A - mu θ) ≤ mu θ * Real.exp A := by
      rw [Real.sinh_eq, Real.sinh_eq]
      have h1 : 1 - Real.exp (-mu θ) ≤ mu θ := by linarith [Real.add_one_le_exp (-mu θ)]
      have he1 : Real.exp A - Real.exp (A - mu θ) = Real.exp A * (1 - Real.exp (-mu θ)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2
      have he2 : Real.exp (-(A - mu θ)) - Real.exp (-A) = Real.exp (-(A - mu θ)) * (1 - Real.exp (-mu θ)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have he3 : Real.exp (-(A - mu θ)) ≤ Real.exp A := Real.exp_le_exp.mpr (by linarith only [hA_ge_mu, hμ_pos])
      have h1_nn : 0 ≤ 1 - Real.exp (-mu θ) := by
        have : Real.exp (-mu θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hμ_pos])
        linarith
      nlinarith only [he1, he2, he3, h1, h1_nn, Real.exp_pos A]
    have hmul_k : ((k : ℝ) / (2 * (M : ℝ) + 2)) * ((M : ℝ) + 1) = (k : ℝ) / 2 := by
      have hM1 : (M : ℝ) + 1 ≠ 0 := hM_pos.ne'
      field_simp [hM1]
    have hmu_prod : (k : ℝ) / 2 ≤ mu θ * ((M : ℝ) + 1) := by
      nlinarith only [hμ_ge, hmul_k, hM_pos]
    have hsh_lo : Real.exp (mu θ * ((M : ℝ) + 1)) / 4 ≤ Real.sinh (mu θ * ((M : ℝ) + 1)) := by
      have hx_half : (1 / 2 : ℝ) ≤ mu θ * ((M : ℝ) + 1) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
        linarith only [hmu_prod, hk1]
      rw [Real.sinh_eq]
      have he : Real.exp (-(mu θ * ((M : ℝ) + 1))) ≤ Real.exp (-1) * Real.exp (mu θ * ((M : ℝ) + 1)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx_half])
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      nlinarith only [he, he1, Real.exp_pos (mu θ * ((M : ℝ) + 1))]
    have hfrac : (Real.sinh A - Real.sinh (A - mu θ)) / Real.sinh (mu θ * ((M : ℝ) + 1)) ≤
        (16 * (k : ℝ) / ((M : ℝ) + 1)) * Real.exp (-((y : ℝ) / (2 * ((M : ℝ) + 1))) * k) := by
      have hA_exp : Real.exp A / Real.exp (mu θ * ((M : ℝ) + 1)) = Real.exp (-mu θ * (y : ℝ)) := by
        rw [← Real.exp_sub]; congr 1; dsimp [A]; ring
      have hexp_k : Real.exp (-mu θ * (y : ℝ)) ≤ Real.exp (-((y : ℝ) / (2 * ((M : ℝ) + 1))) * k) := by
        apply Real.exp_le_exp.mpr
        have hprod : ((y : ℝ) / (2 * ((M : ℝ) + 1))) * (k : ℝ) = ((k : ℝ) / (2 * (M : ℝ) + 2)) * (y : ℝ) := by ring
        nlinarith only [hμ_ge, hy_pos, hprod]
      calc (Real.sinh A - Real.sinh (A - mu θ)) / Real.sinh (mu θ * ((M : ℝ) + 1))
          ≤ (mu θ * Real.exp A) / (Real.exp (mu θ * ((M : ℝ) + 1)) / 4) :=
            div_le_div₀ (by positivity) hdiff_le (by positivity) hsh_lo
        _ = 4 * mu θ * (Real.exp A / Real.exp (mu θ * ((M : ℝ) + 1))) := by ring
        _ = 4 * mu θ * Real.exp (-mu θ * (y : ℝ)) := by rw [hA_exp]
        _ ≤ 4 * (4 * (k : ℝ) / ((M : ℝ) + 1)) * Real.exp (-((y : ℝ) / (2 * ((M : ℝ) + 1))) * k) :=
            mul_le_mul (by linarith only [hμ_le]) hexp_k (Real.exp_pos _).le (by positivity)
        _ = (16 * (k : ℝ) / ((M : ℝ) + 1)) * Real.exp (-((y : ℝ) / (2 * ((M : ℝ) + 1))) * k) := by ring
    -- Elementary `u * exp(-u) ≤ exp(-u/2)`? Here `u = y*k / (4*(M+1))`, `u ≤ exp(u)` so `u * exp(-2u) ≤ exp(-u)`:
    have hu_exp : (16 * (k : ℝ) / ((M : ℝ) + 1)) * Real.exp (-((y : ℝ) / (2 * ((M : ℝ) + 1))) * k) ≤
        (64 / (y : ℝ)) * Real.exp (-((y : ℝ) / (4 * ((M : ℝ) + 1))) * k) := by
      set u : ℝ := (y : ℝ) / (4 * ((M : ℝ) + 1)) * (k : ℝ)
      have hu1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hmul_e : Real.exp u * Real.exp (-(2 * u)) = Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hu_le : u * Real.exp (-(2 * u)) ≤ Real.exp (-u) := by
        have := mul_le_mul_of_nonneg_right hu1 (Real.exp_pos (-(2 * u))).le
        linarith only [this, hmul_e]
      have heq1 : -((y : ℝ) / (2 * ((M : ℝ) + 1))) * (k : ℝ) = -(2 * u) := by
        dsimp [u]; field_simp [hM_pos.ne']; ring
      have heq2 : -((y : ℝ) / (4 * ((M : ℝ) + 1))) * (k : ℝ) = -u := by dsimp [u]; ring
      have heq3 : 16 * (k : ℝ) / ((M : ℝ) + 1) = (64 / (y : ℝ)) * u := by
        dsimp [u]; field_simp [hy_pos.ne', hM_pos.ne']; ring
      rw [heq1, heq2, heq3, mul_assoc]
      exact mul_le_mul_of_nonneg_left hu_le (by positivity)
    have hfac :
        Real.sin (θ * (x + (M : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
          (Real.sinh (mu θ * ((M : ℝ) + 1 - y)) / Real.sinh (mu θ * ((M : ℝ) + 1))) -
        Real.sin (θ * (x + (M : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
          (Real.sinh (mu θ * ((M : ℝ) + 1 - ((y + 1 : ℤ) : ℝ))) / Real.sinh (mu θ * ((M : ℝ) + 1))) =
        Real.sin (θ * (x + (M : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
          ((Real.sinh A - Real.sinh (A - mu θ)) / Real.sinh (mu θ * ((M : ℝ) + 1))) := by
      rw [hsub_arg]; dsimp [A]; ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hdiff_nn hsh_pos.le)]
    have hs1 : |Real.sin (θ * (x + (M : ℝ) + 1))| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin (Real.pi * k / 2)| ≤ 1 := Real.abs_sin_le_one _
    have h12 : |Real.sin (θ * (x + (M : ℝ) + 1))| * |Real.sin (Real.pi * k / 2)| ≤ 1 := by
      nlinarith only [hs1, hs2, abs_nonneg (Real.sin (θ * (x + (M : ℝ) + 1))), abs_nonneg (Real.sin (Real.pi * k / 2))]
    exact (mul_le_mul h12 (hfrac.trans hu_exp) (div_nonneg hdiff_nn hsh_pos.le) (by norm_num)).trans_eq (one_mul _)
  rw [← Finset.mul_sum] at hsum
  have hα0 : 0 < (y : ℝ) / (4 * ((M : ℝ) + 1)) := by positivity
  have hα1 : (y : ℝ) / (4 * ((M : ℝ) + 1)) ≤ 1 := by
    have : (y : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : y ≤ M)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hg := geom_exp_bound hα0 hα1 (2 * M + 2)
  calc (1 / ((M : ℝ) + 1)) * _
      ≤ (1 / ((M : ℝ) + 1)) * ((64 / (y : ℝ)) * (2 / ((y : ℝ) / (4 * ((M : ℝ) + 1))))) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))) (by positivity)
    _ = 512 / (y : ℝ) ^ 2 := by field_simp [hy_pos.ne', hM_pos.ne']; ring

/-- Finite Parseval lower bound on a single horizontal row `y`:
`∑_{x=-M}^{M} (GR M (x, y) - GR M (x, y+1))^2 ≥ 1 / (1500000 * y^3)` for `4 ≤ y` and `8 * y ≤ M`. -/
lemma GR_row_l2_lower {M : ℕ} {y : ℕ} (hy4 : 4 ≤ y) (hMy : 8 * y ≤ M) :
    (1 : ℝ) / (1500000 * (y : ℝ) ^ 3) ≤
    ∑ x ∈ Icc (-(M : ℤ)) M, (GR M (x, y) - GR M (x, (y : ℤ) + 1)) ^ 2 := by
  let N : ℕ := 2 * M + 2
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  let c : ℕ → ℝ := fun k =>
    let θ := Real.pi * k / N
    Real.sin (Real.pi * k / 2) *
      ((Real.sinh (mu θ * ((M : ℝ) + 1 - y)) - Real.sinh (mu θ * ((M : ℝ) + 1 - ((y : ℤ) + 1 : ℤ)))) /
        Real.sinh (mu θ * ((M : ℝ) + 1)))
  -- Express `GR M (x, y) - GR M (x, y+1)` as `(2 / N) * ∑ k, c k * sin (π * k * a / N)` where `a = (x + M + 1).toNat`.
  have hreindex : ∑ x ∈ Icc (-(M : ℤ)) M, (GR M (x, y) - GR M (x, (y : ℤ) + 1)) ^ 2 =
      ∑ a ∈ Ico 1 N, ((2 / (N : ℝ)) * ∑ k ∈ Ico 1 N, c k * Real.sin (Real.pi * k * a / N)) ^ 2 := by
    refine Finset.sum_nbij' (fun x => (x + (M : ℤ) + 1).toNat) (fun a => (a : ℤ) - (M : ℤ) - 1) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_Icc, mem_Ico, N] at hx ⊢; omega
    · intro a ha; simp only [mem_Ico, mem_Icc, N] at ha ⊢; omega
    · intro x hx; simp only [mem_Icc] at hx; omega
    · intro a ha; simp only [mem_Ico] at ha; omega
    · intro x hx
      simp only [mem_Icc] at hx
      have hm1 : (x, (y : ℤ)) ∈ box M := by simp [box]; omega
      have hm2 : (x, (y : ℤ) + 1) ∈ box M := by simp [box]; omega
      simp only [GR, hm1, hm2, if_true, Int.cast_natCast]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hcoef : (1 / ((M : ℝ) + 1)) = 2 / (N : ℝ) := by
        dsimp [N]; push_cast; field_simp [hM_pos.ne']
      rw [hcoef]; congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      have haR : (((x + (M : ℤ) + 1).toNat : ℕ) : ℝ) = (x : ℝ) + (M : ℝ) + 1 := by
        have hnn : 0 ≤ x + (M : ℤ) + 1 := by omega
        have := Int.toNat_of_nonneg hnn
        have hR : (((x + (M : ℤ) + 1).toNat : ℤ) : ℝ) = ((x + (M : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at hR ⊢; linarith
      dsimp only [c, N]
      rw [haR]
      have harg : Real.pi * k / (2 * M + 2 : ℕ) * ((x : ℝ) + (M : ℝ) + 1) =
          Real.pi * k * ((x : ℝ) + (M : ℝ) + 1) / (2 * M + 2 : ℕ) := by ring
      rw [harg]; ring
  -- Parseval via `sine_orth`:
  have hparseval : ∑ a ∈ Ico 1 N, ((2 / (N : ℝ)) * ∑ k ∈ Ico 1 N, c k * Real.sin (Real.pi * k * a / N)) ^ 2 =
      (2 / (N : ℝ)) * ∑ k ∈ Ico 1 N, (c k) ^ 2 := by
    have hexp : ∀ a ∈ Ico 1 N,
        ((2 / (N : ℝ)) * ∑ k ∈ Ico 1 N, c k * Real.sin (Real.pi * k * a / N)) ^ 2 =
        (2 / (N : ℝ)) * ∑ k ∈ Ico 1 N, ∑ l ∈ Ico 1 N,
          c k * c l * ((2 / (N : ℝ)) * (Real.sin (Real.pi * a * k / N) * Real.sin (Real.pi * a * l / N))) := by
      intro a _
      rw [mul_pow, sq (∑ k ∈ Ico 1 N, _), Finset.sum_mul_sum]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have h1 : Real.pi * k * a / (N : ℝ) = Real.pi * a * k / (N : ℝ) := by ring
      have h2 : Real.pi * l * a / (N : ℝ) = Real.pi * a * l / (N : ℝ) := by ring
      rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_comm]
    have hinner : ∑ l ∈ Ico 1 N, ∑ a ∈ Ico 1 N,
        c k * c l * ((2 / (N : ℝ)) * (Real.sin (Real.pi * a * k / N) * Real.sin (Real.pi * a * l / N))) =
        ∑ l ∈ Ico 1 N, if k = l then (c k) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have horth := sine_orth hN1 (mem_Ico.mp hk) (mem_Ico.mp hl)
      rw [horth]
      by_cases hkl : k = l
      · subst hkl; simp [sq]
      · simp [hkl]
    rw [hinner, Finset.sum_ite_eq, if_pos hk]
  rw [hreindex, hparseval]
  -- Keep odd `k` in `S = (Ico 1 N).filter (fun k => k % 2 = 1 ∧ M + 1 ≤ 2 * y * k ∧ 2 * y * k ≤ 2 * (M + 1))`.
  let S : Finset ℕ := (Ico 1 N).filter (fun k => k % 2 = 1 ∧ M + 1 ≤ 2 * y * k ∧ 2 * y * k ≤ 2 * (M + 1))
  have hS_term : ∀ k ∈ S, (1 : ℝ) / (250000 * (y : ℝ) ^ 2) ≤ (c k) ^ 2 := by
    intro k hk
    simp only [S, mem_filter, mem_Ico] at hk
    rcases hk with ⟨⟨hk1, hkN⟩, hodd, hlo, hhi⟩
    set θ : ℝ := Real.pi * k / N
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ Real.pi := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN.le
      dsimp [θ]; rw [div_le_iff₀ hN_pos]; nlinarith only [this, Real.pi_pos]
    have hμ_ge : 1 / (4 * (y : ℝ)) ≤ mu θ := by
      have h1 := mu_ge hθ0 hθ1
      have hloR : (M : ℝ) + 1 ≤ 2 * (y : ℝ) * (k : ℝ) := by exact_mod_cast hlo
      have heq : θ / Real.pi = (k : ℝ) / (2 * ((M : ℝ) + 1)) := by
        dsimp [θ, N]; push_cast; field_simp [Real.pi_ne_zero]
      have h2 : 1 / (4 * (y : ℝ)) ≤ (k : ℝ) / (2 * ((M : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hloR]
      linarith only [h1, heq, h2]
    have hμ_le : mu θ ≤ 4 / (y : ℝ) := by
      have h1 := mu_le_two_theta hθ0 hθ1
      have hhiR : 2 * (y : ℝ) * (k : ℝ) ≤ 2 * ((M : ℝ) + 1) := by exact_mod_cast hhi
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h2 : 2 * θ ≤ 4 / (y : ℝ) := by
        dsimp [θ, N]; push_cast
        have hlhs : 2 * (Real.pi * (k : ℝ) / (2 * (M : ℝ) + 2)) =
            (2 * Real.pi * (k : ℝ)) / (2 * (M : ℝ) + 2) := by ring
        rw [hlhs, div_le_div_iff₀ (by positivity) hy_pos]
        have h3 : Real.pi * (k : ℝ) * (y : ℝ) ≤ 4 * ((M : ℝ) + 1) := by
          have : (k : ℝ) * (y : ℝ) ≤ (M : ℝ) + 1 := by linarith only [hhiR]
          have hky : 0 < (k : ℝ) * (y : ℝ) := mul_pos hk_pos hy_pos
          nlinarith only [hpi, this, hky]
        nlinarith only [h3]
      linarith only [h1, h2]
    have hμ_pos : 0 < mu θ := lt_of_lt_of_le (by positivity) hμ_ge
    have hμ_le1 : mu θ ≤ 1 := hμ_le.trans (by
      have : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
      rw [div_le_one hy_pos]; exact this)
    have hμy_le4 : mu θ * (y : ℝ) ≤ 4 := by
      have := mul_le_mul_of_nonneg_right hμ_le hy_pos.le
      rwa [div_mul_cancel₀ _ hy_pos.ne'] at this
    -- Lower bound `sinh A - sinh (A - mu) ≥ (1/2) * exp A * (1 - exp (-mu)) ≥ (mu / 4) * exp A`
    set A : ℝ := mu θ * ((M : ℝ) + 1 - (y : ℝ))
    have hsub_arg : mu θ * ((M : ℝ) + 1 - ((y : ℤ) + 1 : ℤ)) = A - mu θ := by
      dsimp [A]; push_cast; ring
    have hnum_ge : (mu θ / 4) * Real.exp A ≤ Real.sinh A - Real.sinh (A - mu θ) := by
      rw [Real.sinh_eq, Real.sinh_eq]
      have h1 : mu θ / 2 ≤ 1 - Real.exp (-mu θ) := one_sub_exp_neg_ge hμ_pos.le hμ_le1
      have h2 : Real.exp (-A) ≤ Real.exp (-(A - mu θ)) := Real.exp_le_exp.mpr (by linarith only [hμ_pos])
      have h3 : Real.exp A - Real.exp (A - mu θ) = Real.exp A * (1 - Real.exp (-mu θ)) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2
      nlinarith only [h1, h2, h3, Real.exp_pos A]
    have hden_pos : 0 < Real.sinh (mu θ * ((M : ℝ) + 1)) := Real.sinh_pos_iff.mpr (by positivity)
    have hden_le : Real.sinh (mu θ * ((M : ℝ) + 1)) ≤ Real.exp (mu θ * ((M : ℝ) + 1)) / 2 := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-(mu θ * ((M : ℝ) + 1)))]
    have hratio_ge : (1 : ℝ) / (500 * (y : ℝ)) ≤
        (Real.sinh A - Real.sinh (A - mu θ)) / Real.sinh (mu θ * ((M : ℝ) + 1)) := by
      have hA_exp : Real.exp A / Real.exp (mu θ * ((M : ℝ) + 1)) = Real.exp (-mu θ * (y : ℝ)) := by
        rw [← Real.exp_sub]; congr 1; dsimp [A]; ring
      have he4 : (1 : ℝ) / 60 ≤ Real.exp (-4) := by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 4)]
        have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have he4' : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he4']
        have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        have hsq : (Real.exp 1) ^ 2 ≤ 2.72 ^ 2 := by nlinarith only [he1, hpos]
        nlinarith only [hsq, sq_nonneg (Real.exp 1)]
      have he_my : (1 : ℝ) / 60 ≤ Real.exp (-mu θ * (y : ℝ)) :=
        he4.trans (Real.exp_le_exp.mpr (by linarith only [hμy_le4]))
      calc (1 : ℝ) / (500 * (y : ℝ))
          ≤ (1 / (8 * (y : ℝ))) * (1 / 60) := by
            rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith only [hy_pos]
        _ ≤ (mu θ / 2) * Real.exp (-mu θ * (y : ℝ)) :=
            mul_le_mul (by linarith only [hμ_ge, show (1 : ℝ) / (8 * (y : ℝ)) = (1 / (4 * (y : ℝ))) / 2 by ring])
              he_my (by norm_num) (by positivity)
        _ = (mu θ / 4) * Real.exp A / (Real.exp (mu θ * ((M : ℝ) + 1)) / 2) := by
            rw [← hA_exp]; field_simp [(Real.exp_pos _).ne']; ring
        _ ≤ (Real.sinh A - Real.sinh (A - mu θ)) / Real.sinh (mu θ * ((M : ℝ) + 1)) :=
            div_le_div₀ (le_trans (by positivity) hnum_ge) hnum_ge hden_pos hden_le
    -- `sin (π * k / 2) ^ 2 = 1` for odd `k`
    have hsin_sq : (Real.sin (Real.pi * k / 2)) ^ 2 = 1 := by
      have hcos0 : Real.cos (Real.pi * k / 2) = 0 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
        have heq : Real.pi * ((2 * j + 1 : ℕ) : ℝ) / 2 = (j : ℝ) * Real.pi + Real.pi / 2 := by
          push_cast; ring
        rw [heq, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
      nlinarith only [Real.sin_sq_add_cos_sq (Real.pi * k / 2), hcos0]
    have hc_sq : (c k) ^ 2 = ((Real.sinh A - Real.sinh (A - mu θ)) / Real.sinh (mu θ * ((M : ℝ) + 1))) ^ 2 := by
      dsimp only [c]; rw [hsub_arg, mul_pow, hsin_sq, one_mul]
    rw [hc_sq]
    have hsq := pow_le_pow_left₀ (by positivity) hratio_ge 2
    calc (1 : ℝ) / (250000 * (y : ℝ) ^ 2) = ((1 : ℝ) / (500 * (y : ℝ))) ^ 2 := by ring
      _ ≤ _ := hsq
  -- Lower bound `S.card ≥ (M + 1) / (6 * y)`:
  have hS_card : ((M : ℝ) + 1) / (6 * (y : ℝ)) ≤ (S.card : ℝ) := by
    let q : ℕ := (M + 1) / y
    let a0 : ℕ := q / 2 + 1
    let b0 : ℕ := q
    have ha0_eq : a0 = (M + 1) / (2 * y) + 1 := by
      dsimp [a0, q]; rw [Nat.div_div_eq_div_mul, mul_comm]
    have hq_ge : 8 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    let J : Finset ℕ := (Icc (a0 / 2) ((b0 - 1) / 2)).image (fun j => 2 * j + 1)
    have hJ_sub : J ⊆ S := by
      intro k hk
      simp only [J, mem_image, mem_Icc] at hk
      rcases hk with ⟨j, ⟨hj1, hj2⟩, rfl⟩
      simp only [S, mem_filter, mem_Ico, N]
      have ha_mul : M + 1 < 2 * y * a0 := by
        rw [ha0_eq]
        have := Nat.lt_div_mul_add (a := M + 1) (b := 2 * y) (by omega)
        nlinarith
      have hb_mul : y * b0 ≤ M + 1 := Nat.mul_div_le (M + 1) y
      have hb0_ge : 8 ≤ b0 := hq_ge
      have hk_lo : a0 ≤ 2 * j + 1 := by omega
      have hk_hi : 2 * j + 1 ≤ b0 := by omega
      refine ⟨⟨by omega, by nlinarith⟩, by omega, by nlinarith, by nlinarith⟩
    have hJ_card : J.card = (Icc (a0 / 2) ((b0 - 1) / 2)).card :=
      Finset.card_image_of_injective _ (fun _ _ h => by omega)
    have hcard_le : (b0 - 1) / 2 + 1 - a0 / 2 ≤ S.card := by
      have h1 := Finset.card_le_card hJ_sub
      rw [hJ_card, Nat.card_Icc] at h1
      exact h1
    have hq_lin : q + 1 ≤ 6 * ((b0 - 1) / 2 + 1 - a0 / 2) := by
      dsimp [a0, b0]; omega
    have hnat_lo : M + 1 ≤ 6 * y * ((b0 - 1) / 2 + 1 - a0 / 2) := by
      have hrem : M + 1 < y * (q + 1) := by
        have := Nat.lt_div_mul_add (a := M + 1) (b := y) (by omega)
        dsimp [q]; nlinarith
      nlinarith
    have hnat_S : M + 1 ≤ S.card * (6 * y) := by
      have h1 := le_trans hnat_lo (Nat.mul_le_mul_left (6 * y) hcard_le)
      linarith [mul_comm (6 * y) S.card]
    exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hnat_S)
  have hsum_ge : (S.card : ℝ) * ((1 : ℝ) / (250000 * (y : ℝ) ^ 2)) ≤ ∑ k ∈ Ico 1 N, (c k) ^ 2 := by
    calc (S.card : ℝ) * ((1 : ℝ) / (250000 * (y : ℝ) ^ 2))
        = ∑ _k ∈ S, ((1 : ℝ) / (250000 * (y : ℝ) ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, (c k) ^ 2 := Finset.sum_le_sum hS_term
      _ ≤ ∑ k ∈ Ico 1 N, (c k) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hcoef : 2 / (N : ℝ) = 1 / ((M : ℝ) + 1) := by dsimp [N]; push_cast; field_simp [hM_pos.ne']
  rw [hcoef]
  calc (1 : ℝ) / (1500000 * (y : ℝ) ^ 3)
      = (1 / ((M : ℝ) + 1)) * ((((M : ℝ) + 1) / (6 * (y : ℝ))) * ((1 : ℝ) / (250000 * (y : ℝ) ^ 2))) := by
        field_simp [hM_pos.ne', hy_pos.ne']; ring
    _ ≤ (1 / ((M : ℝ) + 1)) * ((S.card : ℝ) * ((1 : ℝ) / (250000 * (y : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_card (by positivity)) (by positivity)
    _ ≤ (1 / ((M : ℝ) + 1)) * ∑ k ∈ Ico 1 N, (c k) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- **Unconditional linear lower bound on Ho2ru's energy deficit**:
`n / 10^11 ≤ n^2 * q 0 - (E n - n)` for all `n ≥ 1`. -/
theorem energyDeficit_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 100000000000 ≤ (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - n : ℤ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨u, hbest⟩ := RotorDual.exists_best n
  obtain ⟨B, hB⟩ := hbest.1
  let R : ℕ := 32 * Nat.sqrt n + 32
  have hR_ge : 32 ≤ R := by dsimp [R]; omega
  have hR_sq_ge : 1024 * n ≤ R ^ 2 := by
    have h1 : n < (Nat.sqrt n + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt n
    dsimp [R]; nlinarith
  have hR_sq_le : R ^ 2 ≤ 4096 * n := by
    have h1 : 1 ≤ Nat.sqrt n := Nat.one_le_iff_ne_zero.mpr (by
      intro h; have := Nat.lt_succ_sqrt n; rw [h] at this; omega)
    have h2 : (Nat.sqrt n) ^ 2 ≤ n := by simpa [pow_two] using Nat.sqrt_le n
    dsimp [R]; nlinarith
  let M : ℕ := max (max B.toNat (16 * R + 4)) (100000000 * n)
  have hBM : B ≤ (M : ℤ) := by
    have : B.toNat ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    omega
  have hRM : 16 * R + 4 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hnM : 100000000 * n ≤ M := le_max_right _ _
  have hM_ge : 1 ≤ M := by omega
  have hu_off : ∀ p, p ∉ box M → u p = 0 := inBox_to_box hB hBM
  have hu_inbox : RotorDual.InBox ((M : ℤ) + 1) u := by
    intro p hp; apply hu_off
    intro hb; apply hp
    rcases p with ⟨x, y⟩; simp only [RotorDual.verts, box, mem_product, mem_Icc] at hb ⊢; omega
  let f : Pt → ℝ := fun p => (u p : ℝ) - (n : ℝ) * GR M p
  -- Exact energy identity: `∑_{edges(M+1)} (rgrad f)^2 = n^2 * GR M (0, 1) - (E n - n)`.
  have hexpand : ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 =
      (n : ℝ) ^ 2 * GR M (0, 1) - ((RotorDual.E n - n : ℤ) : ℝ) := by
    have h1 : ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 =
        (∑ e ∈ edges ((M : ℤ) + 1), (rgrad (fun p => (u p : ℝ)) e) ^ 2) -
        2 * (n : ℝ) * (∑ e ∈ edges ((M : ℤ) + 1), rgrad (GR M) e * rgrad (fun p => (u p : ℝ)) e) +
        (n : ℝ) ^ 2 * (∑ e ∈ edges ((M : ℤ) + 1), rgrad (GR M) e * rgrad (GR M) e) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by
        have : rgrad f e = rgrad (fun p => (u p : ℝ)) e - (n : ℝ) * rgrad (GR M) e := by
          simp [rgrad_eq_sub, f]; ring
        rw [this]; ring
    have hdir : ∑ e ∈ edges ((M : ℤ) + 1), (rgrad (fun p => (u p : ℝ)) e) ^ 2 =
        (RotorDual.dirichlet u : ℝ) := by
      rw [RotorDual.dirichlet_eq hu_inbox]; push_cast
      exact Finset.sum_congr rfl fun e _ => by rw [cast_grad]
    have hcross : ∑ e ∈ edges ((M : ℤ) + 1), rgrad (GR M) e * rgrad (fun p => (u p : ℝ)) e = (u (0, 1) : ℝ) := by
      rw [rby_parts_lap M (fun p hp => by simp [hu_off p hp]) (GR M)]
      have hcongr : ∑ v ∈ box M, lap (GR M) v * (u v : ℝ) =
          ∑ v ∈ box M, if v = (0, 1) then (u (0, 1) : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [GR_lap hv]; by_cases h : v = (0, 1) <;> simp [h]
      rw [hcongr, Finset.sum_ite_eq']
      simp [show ((0 : ℤ), (1 : ℤ)) ∈ box M by simp [box]; omega]
    have hself : ∑ e ∈ edges ((M : ℤ) + 1), rgrad (GR M) e * rgrad (GR M) e = GR M (0, 1) := by
      rw [rby_parts_lap M (fun p hp => GR_off hp) (GR M)]
      have hcongr : ∑ v ∈ box M, lap (GR M) v * GR M v =
          ∑ v ∈ box M, if v = (0, 1) then GR M (0, 1) else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [GR_lap hv]; by_cases h : v = (0, 1) <;> simp [h]
      rw [hcongr, Finset.sum_ite_eq']
      simp [show ((0 : ℤ), (1 : ℤ)) ∈ box M by simp [box]; omega]
    have hatt : (RotorDual.objective n u : ℝ) = ((RotorDual.E n - n : ℤ) : ℝ) := by
      exact_mod_cast RotorDual.attained hbest
    rw [h1, hdir, hcross, hself, ← hatt, RotorDual.objective]; push_cast; ring
  -- Lower bound `∑_{edges(M+1)} (rgrad f)^2` over south edges `(true, x-1, y)` for `y ∈ [R, 2R]`, `x ∈ [-M, M]`:
  let Sset : Finset Edge := (Icc R (2 * R) ×ˢ Icc (-(M : ℤ)) M).image (fun p => (true, p.2 - 1, (p.1 : ℤ)))
  have hS_sub : Sset ⊆ edges ((M : ℤ) + 1) := by
    intro e he; simp only [Sset, mem_image, mem_product, mem_Icc] at he
    rcases he with ⟨⟨y, x⟩, ⟨hy, hx⟩, rfl⟩
    simp only [edges, hedges, mem_union, mem_product, mem_singleton, mem_Icc, true_and]; left; omega
  have hS_inj : Set.InjOn (fun p : ℕ × ℤ => (true, p.2 - 1, (p.1 : ℤ)))
      ((Icc R (2 * R) ×ˢ Icc (-(M : ℤ)) M : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) := by
    rintro ⟨y1, x1⟩ _ ⟨y2, x2⟩ _ h
    simp only [Prod.mk.injEq, true_and] at h
    exact Prod.ext (by omega) (by omega)
  have hrow_ge : ∀ y ∈ Icc R (2 * R),
      (n : ℝ) ^ 2 / (1500000 * (y : ℝ) ^ 3) ≤
      ∑ x ∈ Icc (-(M : ℤ)) M, (rgrad f (true, x - 1, (y : ℤ))) ^ 2 := by
    intro y hy
    simp only [mem_Icc] at hy
    have hpt : ∀ x ∈ Icc (-(M : ℤ)) M,
        ((n : ℝ) * (GR M (x, (y : ℤ)) - GR M (x, (y : ℤ) + 1))) ^ 2 ≤
        (rgrad f (true, x - 1, (y : ℤ))) ^ 2 := by
      intro x hx
      simp only [mem_Icc] at hx
      have hsmall : |(n : ℝ) * rgrad (GR M) (true, x - 1, (y : ℤ))| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hn_pos]
        have hrg : |rgrad (GR M) (true, x - 1, (y : ℤ))| = |GR M (x, (y : ℤ)) - GR M (x, (y : ℤ) + 1)| := by
          simp only [rgrad, if_true, sub_add_cancel]; rw [abs_sub_comm]
        rw [hrg]
        have hv := GR_vdiff_le hx (by omega : 1 ≤ (y : ℤ)) (by omega : (y : ℤ) + 1 ≤ (M : ℤ))
        have hy_sq : 1024 * (n : ℝ) ≤ (y : ℝ) ^ 2 := by
          have h1 : R ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy.1 2
          exact_mod_cast le_trans hR_sq_ge h1
        have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
        calc (n : ℝ) * |GR M (x, (y : ℤ)) - GR M (x, (y : ℤ) + 1)|
            ≤ (n : ℝ) * (512 / (y : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (by simpa using hv) hn_pos.le
          _ ≤ (n : ℝ) * (512 / (1024 * (n : ℝ))) := by gcongr
          _ = 1 / 2 := by field_simp [hn_pos.ne']; norm_num
      have hrf : rgrad f (true, x - 1, (y : ℤ)) =
          ((u (x, (y : ℤ) + 1) - u (x, (y : ℤ)) : ℤ) : ℝ) - (n : ℝ) * rgrad (GR M) (true, x - 1, (y : ℤ)) := by
        simp only [rgrad, f, if_true, sub_add_cancel]; push_cast; ring
      rw [hrf]
      have hsq := sq_sub_int_ge (u (x, (y : ℤ) + 1) - u (x, (y : ℤ))) hsmall
      have heq : ((n : ℝ) * rgrad (GR M) (true, x - 1, (y : ℤ))) ^ 2 =
          ((n : ℝ) * (GR M (x, (y : ℤ)) - GR M (x, (y : ℤ) + 1))) ^ 2 := by
        simp only [rgrad, if_true, sub_add_cancel]; ring
      rwa [heq] at hsq
    have hparse := GR_row_l2_lower (M := M) (y := y) (by omega) (by omega)
    calc (n : ℝ) ^ 2 / (1500000 * (y : ℝ) ^ 3)
        = (n : ℝ) ^ 2 * ((1 : ℝ) / (1500000 * (y : ℝ) ^ 3)) := by ring
      _ ≤ (n : ℝ) ^ 2 * ∑ x ∈ Icc (-(M : ℤ)) M, (GR M (x, y) - GR M (x, (y : ℤ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hparse (sq_nonneg _)
      _ = ∑ x ∈ Icc (-(M : ℤ)) M, ((n : ℝ) * (GR M (x, (y : ℤ)) - GR M (x, (y : ℤ) + 1))) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ x ∈ Icc (-(M : ℤ)) M, (rgrad f (true, x - 1, (y : ℤ))) ^ 2 := Finset.sum_le_sum hpt
  have hsum_rows : (n : ℝ) / 50000000000 ≤ ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hcardR : (R : ℝ) ≤ ((Icc R (2 * R)).card : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : R ≤ 2 * R + 1 - R)
    have hR_le : (R : ℝ) ^ 2 ≤ 4096 * (n : ℝ) := by exact_mod_cast hR_sq_le
    calc (n : ℝ) / 50000000000
        ≤ (n : ℝ) ^ 2 / (12000000 * (R : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [hR_le, hn_pos]
      _ = (R : ℝ) * ((n : ℝ) ^ 2 / (1500000 * (2 * (R : ℝ)) ^ 3)) := by
          field_simp [hR_pos.ne']; ring
      _ ≤ ((Icc R (2 * R)).card : ℝ) * ((n : ℝ) ^ 2 / (1500000 * (2 * (R : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = ∑ _y ∈ Icc R (2 * R), ((n : ℝ) ^ 2 / (1500000 * (2 * (R : ℝ)) ^ 3)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Icc R (2 * R), ((n : ℝ) ^ 2 / (1500000 * (y : ℝ) ^ 3)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hy1 : (y : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast (mem_Icc.mp hy).2
          have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp hy).1; omega : 0 < y)
          gcongr
      _ ≤ ∑ y ∈ Icc R (2 * R), ∑ x ∈ Icc (-(M : ℤ)) M, (rgrad f (true, x - 1, (y : ℤ))) ^ 2 :=
          Finset.sum_le_sum hrow_ge
      _ = ∑ e ∈ Sset, (rgrad f e) ^ 2 := by
          rw [← Finset.sum_product', Finset.sum_image hS_inj]
      _ ≤ ∑ e ∈ edges ((M : ℤ) + 1), (rgrad f e) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => sq_nonneg _)
  -- Compare `GR M (0, 1)` with `q 0`: `n^2 * |GR M (0, 1) - q 0| ≤ 20480 * n^2 / (10^7 * n)^2 ≤ n / 10^11`.
  have hGcmp : |q 0 - GR M (0, 1)| ≤ 20480 / ((M : ℝ) + 1) ^ 2 := by
    have hq : Ginf (0, 1) = q 0 := by rw [Ginf_row1]; simp [q, lam]
    simpa [hq] using Ginf_sub_GR hM_ge
  have hM_tail : (n : ℝ) ^ 2 * (GR M (0, 1) - q 0) ≤ (n : ℝ) / 100000000000 := by
    have h1 := (abs_le.mp hGcmp).1
    have hM_big : 100000000 * (n : ℝ) ≤ (M : ℝ) + 1 := by
      have : (100000000 * n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
      linarith
    have hM_sq : (100000000 * (n : ℝ)) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith only [hM_big, hn_pos]
    calc (n : ℝ) ^ 2 * (GR M (0, 1) - q 0)
        ≤ (n : ℝ) ^ 2 * (20480 / ((M : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 * (20480 / (100000000 * (n : ℝ)) ^ 2) := by gcongr
      _ = 20480 / 10000000000000000 := by field_simp [hn_pos.ne']; ring
      _ ≤ (n : ℝ) / 100000000000 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [hn1]
  linarith only [hexpand, hsum_rows, hM_tail]

/-- **Exact two-sided linear order `D(n) = Θ(n)`** for Ho2ru's energy deficit. -/
theorem energyDeficit_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ≤ (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - n : ℤ) : ℝ) ∧
      (n : ℝ) ^ 2 * q 0 - ((RotorDual.E n - n : ℤ) : ℝ) ≤ c₂ * (n : ℝ) := by
  refine ⟨1 / 100000000000, 20608, by norm_num, by norm_num, fun n hn => ?_⟩
  refine ⟨?_, deficit_linear hn⟩
  simpa [div_eq_mul_inv, mul_comm] using energyDeficit_lower hn

/-- Submodularity of discrete Dirichlet energy on compact integer potentials. -/
theorem dirichlet_submodular {u v : Pt → ℤ} (hu : RotorDual.Compact u) (hv : RotorDual.Compact v) :
    RotorDual.dirichlet (fun p => min (u p) (v p)) +
    RotorDual.dirichlet (fun p => max (u p) (v p)) ≤
    RotorDual.dirichlet u + RotorDual.dirichlet v := by
  obtain ⟨R₁, hR₁⟩ := hu
  obtain ⟨R₂, hR₂⟩ := hv
  let R : ℤ := max R₁ R₂
  have h1 : RotorDual.InBox R u := RotorDual.in_larger hR₁ (le_max_left _ _)
  have h2 : RotorDual.InBox R v := RotorDual.in_larger hR₂ (le_max_right _ _)
  have hmin : RotorDual.InBox R (fun p => min (u p) (v p)) := fun p hp => by simp [h1 p hp, h2 p hp]
  have hmax : RotorDual.InBox R (fun p => max (u p) (v p)) := fun p hp => by simp [h1 p hp, h2 p hp]
  rw [RotorDual.dirichlet_eq hmin, RotorDual.dirichlet_eq hmax,
      RotorDual.dirichlet_eq h1, RotorDual.dirichlet_eq h2,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ⟨flag, x, y⟩ _ => ?_
  have hpt : ∀ a₁ a₂ b₁ b₂ : ℤ,
      (min a₁ a₂ - min b₁ b₂) ^ 2 + (max a₁ a₂ - max b₁ b₂) ^ 2 ≤ (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
    intro a₁ a₂ b₁ b₂
    rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, ha, hb] <;>
      nlinarith only [ha, hb]
  cases flag <;> simp only [RotorDual.grad] <;> exact hpt _ _ _ _

/-- **Submodular binary layer theorem**: any minimizer `u` of `Phi k` and `v` of `Phi (k+1)`
can be projected to minimizers `u'` of `Phi k` and `v'` of `Phi (k+1)` differing everywhere
by a `{0, 1}`-valued layer `0 ≤ v' - u' ≤ 1`. -/
theorem capacity_binary_step (k : ℤ) :
    ∃ u' v' : Pt → ℤ,
      RotorDual.Compact u' ∧ u' (0, 1) = k ∧ RotorDual.dirichlet u' = (Phi k : ℤ) ∧
      RotorDual.Compact v' ∧ v' (0, 1) = k + 1 ∧ RotorDual.dirichlet v' = (Phi (k + 1) : ℤ) ∧
      ∀ p : Pt, u' p ≤ v' p ∧ v' p ≤ u' p + 1 := by
  obtain ⟨u0, ⟨R₁, hR₁⟩, hu0_val, hu0_dir⟩ := capacity_attained k
  obtain ⟨v0, ⟨R₂, hR₂⟩, hv0_val, hv0_dir⟩ := capacity_attained (k + 1)
  let R : ℤ := max R₁ R₂
  have h1 : RotorDual.InBox R u0 := RotorDual.in_larger hR₁ (le_max_left _ _)
  have h2 : RotorDual.InBox R v0 := RotorDual.in_larger hR₂ (le_max_right _ _)
  let u' : Pt → ℤ := fun p => (u0 p + v0 p) / 2
  let v' : Pt → ℤ := fun p => (u0 p + v0 p + 1) / 2
  have hu'_box : RotorDual.InBox R u' := fun p hp => by simp [u', h1 p hp, h2 p hp]
  have hv'_box : RotorDual.InBox R v' := fun p hp => by simp [v', h1 p hp, h2 p hp]
  have hu'_val : u' (0, 1) = k := by dsimp [u']; rw [hu0_val, hv0_val]; omega
  have hv'_val : v' (0, 1) = k + 1 := by dsimp [v']; rw [hu0_val, hv0_val]; omega
  have hpar : ∀ x₁ x₂ y₁ y₂ : ℤ,
      ((x₁ + x₂) / 2 - (y₁ + y₂) / 2) ^ 2 + ((x₁ + x₂ + 1) / 2 - (y₁ + y₂ + 1) / 2) ^ 2 ≤
      (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 := by
    intro x₁ x₂ y₁ y₂
    have hx : x₁ + x₂ = 2 * ((x₁ + x₂) / 2) + (x₁ + x₂) % 2 := by omega
    have hy : y₁ + y₂ = 2 * ((y₁ + y₂) / 2) + (y₁ + y₂) % 2 := by omega
    have hrx : (x₁ + x₂) % 2 = 0 ∨ (x₁ + x₂) % 2 = 1 := by omega
    have hry : (y₁ + y₂) % 2 = 0 ∨ (y₁ + y₂) % 2 = 1 := by omega
    rcases hrx with hrx | hrx <;> rcases hry with hry | hry
    · have e1 : (x₁ + x₂ + 1) / 2 = (x₁ + x₂) / 2 := by omega
      have e2 : (y₁ + y₂ + 1) / 2 = (y₁ + y₂) / 2 := by omega
      have hdiff : 2 * ((x₁ + x₂) / 2 - (y₁ + y₂) / 2) = (x₁ - y₁) + (x₂ - y₂) := by omega
      have hid : (2 * ((x₁ + x₂) / 2 - (y₁ + y₂) / 2)) ^ 2 + ((x₁ - y₁) - (x₂ - y₂)) ^ 2 =
          2 * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := by rw [hdiff]; ring
      rw [e1, e2]; nlinarith only [hid, sq_nonneg ((x₁ - y₁) - (x₂ - y₂))]
    · have e1 : (x₁ + x₂ + 1) / 2 = (x₁ + x₂) / 2 := by omega
      have e2 : (y₁ + y₂ + 1) / 2 = (y₁ + y₂) / 2 + 1 := by omega
      have hodd : (x₁ - y₁) - (x₂ - y₂) ≠ 0 := by omega
      have hsq1 : 1 ≤ ((x₁ - y₁) - (x₂ - y₂)) ^ 2 := by
        rcases lt_or_gt_of_ne hodd with h | h <;> nlinarith only [h]
      rw [e1, e2]; nlinarith only [hx, hy, hrx, hry, hsq1]
    · have e1 : (x₁ + x₂ + 1) / 2 = (x₁ + x₂) / 2 + 1 := by omega
      have e2 : (y₁ + y₂ + 1) / 2 = (y₁ + y₂) / 2 := by omega
      have hodd : (x₁ - y₁) - (x₂ - y₂) ≠ 0 := by omega
      have hsq1 : 1 ≤ ((x₁ - y₁) - (x₂ - y₂)) ^ 2 := by
        rcases lt_or_gt_of_ne hodd with h | h <;> nlinarith only [h]
      rw [e1, e2]; nlinarith only [hx, hy, hrx, hry, hsq1]
    · have e1 : (x₁ + x₂ + 1) / 2 = (x₁ + x₂) / 2 + 1 := by omega
      have e2 : (y₁ + y₂ + 1) / 2 = (y₁ + y₂) / 2 + 1 := by omega
      have hdiff : 2 * ((x₁ + x₂) / 2 - (y₁ + y₂) / 2) = (x₁ - y₁) + (x₂ - y₂) := by omega
      have hid : (2 * ((x₁ + x₂) / 2 - (y₁ + y₂) / 2)) ^ 2 + ((x₁ - y₁) - (x₂ - y₂)) ^ 2 =
          2 * ((x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := by rw [hdiff]; ring
      rw [e1, e2]; nlinarith only [hid, sq_nonneg ((x₁ - y₁) - (x₂ - y₂))]
  have hsum : RotorDual.dirichlet u' + RotorDual.dirichlet v' ≤
      RotorDual.dirichlet u0 + RotorDual.dirichlet v0 := by
    rw [RotorDual.dirichlet_eq hu'_box, RotorDual.dirichlet_eq hv'_box,
        RotorDual.dirichlet_eq h1, RotorDual.dirichlet_eq h2,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨flag, x, y⟩ _ => ?_
    cases flag <;> simp only [RotorDual.grad, u', v']
    · exact hpar _ _ _ _
    · exact hpar _ _ _ _
  have hu'_ge := capacity_le ⟨R, hu'_box⟩; rw [hu'_val] at hu'_ge
  have hv'_ge := capacity_le ⟨R, hv'_box⟩; rw [hv'_val] at hv'_ge
  refine ⟨u', v', ⟨R, hu'_box⟩, hu'_val, by omega, ⟨R, hv'_box⟩, hv'_val, by omega, fun p => ?_⟩
  dsimp [u', v']; omega

end RotorLog
end
