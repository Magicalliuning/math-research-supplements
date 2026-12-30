import GreenBase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace RotorLog
open Finset Real

private lemma self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh t - 1) t :=
    fun t => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hm : Monotone (fun s => Real.sinh s - s) :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; linarith [Real.one_le_cosh t])
  have := hm hx
  simp only [Real.sinh_zero, sub_self] at this
  linarith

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
        ∑ k ∈ Ico 1 (2 * R + 2), Real.exp (-((y : ℝ) / (2 * R + 2)) * k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      simp only [mem_Ico] at hk
      set θ : ℝ := Real.pi * k / (2 * R + 2 : ℕ)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ Real.pi := by
        have : (k : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hk.2.le
        dsimp [θ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos]
      have hμ_ge : (k : ℝ) / (2 * R + 2) ≤ mu θ := by
        have := mu_ge hθ0 hθ1
        have heq : θ / Real.pi = (k : ℝ) / (2 * R + 2) := by
          dsimp [θ]; push_cast; field_simp [Real.pi_ne_zero]
        linarith
      have hμ_pos : 0 < mu θ := lt_of_lt_of_le (by positivity) hμ_ge
      have hsh_pos : 0 < Real.sinh (mu θ * ((R : ℝ) + 1)) := Real.sinh_pos_iff.mpr (by positivity)
      have hsh_nn : 0 ≤ Real.sinh (mu θ * ((R : ℝ) + 1 - y)) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hμ_pos.le (by
          have : (y : ℝ) ≤ R := by exact_mod_cast hm.2.2
          linarith))
      dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hsh_nn hsh_pos.le)]
      have hs1 : |Real.sin (θ * (x + (R : ℝ) + 1))| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin (Real.pi * k / 2)| ≤ 1 := Real.abs_sin_le_one _
      have hfrac : Real.sinh (mu θ * ((R : ℝ) + 1 - y)) / Real.sinh (mu θ * ((R : ℝ) + 1)) ≤
          Real.exp (-mu θ * y) := by
        rw [div_le_iff₀ hsh_pos]
        have hsub := sinh_sub_le_exp_mul (a := mu θ * ((R : ℝ) + 1)) (b := mu θ * y)
          (by positivity) (by
            have : (y : ℝ) ≤ R := by exact_mod_cast hm.2.2
            nlinarith)
        rw [show mu θ * ((R : ℝ) + 1 - y) = mu θ * ((R : ℝ) + 1) - mu θ * y by ring,
            show -mu θ * y = -(mu θ * y) by ring]
        exact hsub
      have hexp : Real.exp (-mu θ * y) ≤ Real.exp (-((y : ℝ) / (2 * R + 2)) * k) := by
        apply Real.exp_le_exp.mpr
        have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
        have hprod : ((y : ℝ) / (2 * R + 2)) * k = (k : ℝ) / (2 * R + 2) * y := by ring
        nlinarith only [hμ_ge, hy1, hprod]
      have h12 : |Real.sin (θ * (x + (R : ℝ) + 1))| * |Real.sin (Real.pi * k / 2)| ≤ 1 := by
        nlinarith only [hs1, hs2, abs_nonneg (Real.sin (θ * (x + (R : ℝ) + 1))), abs_nonneg (Real.sin (Real.pi * k / 2))]
      exact (mul_le_mul h12 (hfrac.trans hexp) (div_nonneg hsh_nn hsh_pos.le) (by norm_num)).trans_eq (one_mul _)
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
    simp only [Int.cast_abs]
    have hxpos : 1 ≤ |(x : ℝ)| := by exact_mod_cast (Int.one_le_abs hx)
    have hxr : |(x : ℝ)| ≤ (R : ℝ) := by
      rw [abs_le]; exact ⟨by exact_mod_cast hm.1.1, by exact_mod_cast hm.1.2⟩
    have hsum : |∑ j ∈ Ico 1 (R + 1),
        let φ := Real.pi * j / (R + 1 : ℕ)
        Real.sin (φ * y) * Real.sin φ *
          (Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |(x : ℝ)|)) /
            (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))))| ≤
        ∑ j ∈ Ico 1 (R + 1), (Real.pi / 2) * Real.exp (-(|(x : ℝ)| / ((R : ℝ) + 1)) * j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      simp only [mem_Ico] at hj
      set φ : ℝ := Real.pi * j / (R + 1 : ℕ)
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hφ0 : 0 ≤ φ := by positivity
      have hφ1 : φ ≤ Real.pi := by
        have : (j : ℝ) ≤ R + 1 := by exact_mod_cast hj.2.le
        dsimp [φ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos]
      have hμ_ge : (j : ℝ) / ((R : ℝ) + 1) ≤ mu φ := by
        have := mu_ge hφ0 hφ1
        have heq : φ / Real.pi = (j : ℝ) / ((R : ℝ) + 1) := by
          dsimp [φ]; push_cast; field_simp [Real.pi_ne_zero]
        linarith
      have hμ_pos : 0 < mu φ := lt_of_lt_of_le (by positivity) hμ_ge
      have hsh_ν : (j : ℝ) / ((R : ℝ) + 1) ≤ Real.sinh (mu φ) :=
        hμ_ge.trans (self_le_sinh hμ_pos.le)
      have hsh_pos : 0 < Real.sinh (mu φ) := lt_of_lt_of_le (by positivity) hsh_ν
      have hch_pos : 0 < Real.cosh (mu φ * (R + 1 : ℕ)) := Real.cosh_pos _
      have hsh_num_nn : 0 ≤ Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |(x : ℝ)|)) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hμ_pos.le (by push_cast; linarith))
      dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hsh_num_nn (by positivity))]
      have hs1 : |Real.sin (φ * y)| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin φ| ≤ φ := Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hφ0)
      have hsh_le_ch : Real.sinh (mu φ * ((R + 1 : ℕ) : ℝ)) ≤ Real.cosh (mu φ * ((R + 1 : ℕ) : ℝ)) := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(mu φ * ((R + 1 : ℕ) : ℝ)))]
      have hfrac : Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |(x : ℝ)|)) /
          (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))) ≤
          Real.exp (-mu φ * |(x : ℝ)|) / (2 * Real.sinh (mu φ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep := sinh_sub_le_exp_mul (a := mu φ * ((R + 1 : ℕ) : ℝ)) (b := mu φ * |(x : ℝ)|)
          (by positivity) (by push_cast; nlinarith)
        have h1 : Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |(x : ℝ)|)) ≤
            Real.exp (-mu φ * |(x : ℝ)|) * Real.cosh (mu φ * ((R + 1 : ℕ) : ℝ)) := by
          have : mu φ * (((R + 1 : ℕ) : ℝ) - |(x : ℝ)|) = mu φ * ((R + 1 : ℕ) : ℝ) - mu φ * |(x : ℝ)| := by ring
          rw [this]
          calc _ ≤ Real.exp (-(mu φ * |(x : ℝ)|)) * Real.sinh (mu φ * ((R + 1 : ℕ) : ℝ)) := hstep
            _ ≤ Real.exp (-(mu φ * |(x : ℝ)|)) * Real.cosh (mu φ * ((R + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hsh_le_ch (Real.exp_pos _).le
            _ = _ := by rw [show -(mu φ * |(x : ℝ)|) = -mu φ * |(x : ℝ)| by ring]
        nlinarith only [h1, hsh_pos]
      have hratio : φ / (2 * Real.sinh (mu φ)) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hφ_eq : φ = Real.pi * ((j : ℝ) / ((R : ℝ) + 1)) := by dsimp [φ]; push_cast; ring
        have h1 : φ * 2 = Real.pi * (2 * ((j : ℝ) / ((R : ℝ) + 1))) := by rw [hφ_eq]; ring
        nlinarith only [h1, Real.pi_pos, hsh_ν]
      have hexp : Real.exp (-mu φ * |(x : ℝ)|) ≤ Real.exp (-(|(x : ℝ)| / ((R : ℝ) + 1)) * j) := by
        apply Real.exp_le_exp.mpr
        have hprod : (|(x : ℝ)| / ((R : ℝ) + 1)) * j = ((j : ℝ) / ((R : ℝ) + 1)) * |(x : ℝ)| := by ring
        nlinarith only [hμ_ge, hxpos, hprod]
      calc |Real.sin (φ * y)| * |Real.sin φ| *
            (Real.sinh (mu φ * (((R + 1 : ℕ) : ℝ) - |(x : ℝ)|)) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))))
          ≤ 1 * φ * (Real.exp (-mu φ * |(x : ℝ)|) / (2 * Real.sinh (mu φ))) := by
            apply mul_le_mul (mul_le_mul hs1 hs2 (abs_nonneg _) (by norm_num)) hfrac
              (div_nonneg hsh_num_nn (by positivity)) (by linarith)
        _ = (φ / (2 * Real.sinh (mu φ))) * Real.exp (-mu φ * |(x : ℝ)|) := by ring
        _ ≤ (Real.pi / 2) * Real.exp (-(|(x : ℝ)| / ((R : ℝ) + 1)) * j) :=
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
  · push Not at h
    rw [max_eq_left h.le]
    have hx : x ≠ 0 := by intro hz; subst hz; simp at h; omega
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
  have hb := sq_le_sq'
    (by linarith [Real.exp_pos (-(k : ℝ) / 4), mul_nonneg (Nat.cast_nonneg k) (Real.exp_pos (-(k : ℝ) / 2)).le]) ha
  have heq1 : ((k : ℝ) * Real.exp (-(k : ℝ) / 2)) ^ 2 = (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have heq2 : (4 * Real.exp (-(k : ℝ) / 4)) ^ 2 = 16 * Real.exp (-(k : ℝ) / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul, show (4 : ℝ) ^ 2 = 16 by norm_num,
        show ((2 : ℕ) : ℝ) * (-(k : ℝ) / 4) = -(k : ℝ) / 2 by push_cast; ring]
  linarith

/-- Exact identity `sinh(mu θ) ≤ 2 * θ` for `0 ≤ θ ≤ π`. -/
private lemma sinh_mu_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    Real.sinh (mu θ) ≤ 2 * θ := by
  have hs : Real.sinh (mu θ / 2) = Real.sin (θ / 2) := sinh_mu_half θ
  have hs_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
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
  rw [h2, hs]
  nlinarith

/-- Top wall harmonic measure bound: `0 ≤ GR R (x, R) ≤ 512 / (R + 1)^2`. -/
theorem GR_top_le {R : ℕ} (hR : 1 ≤ R) (x : ℤ) :
    GR R (x, R) ≤ 512 / ((R : ℝ) + 1) ^ 2 := by
  by_cases hm : (x, (R : ℤ)) ∈ box R
  · refine (le_abs_self _).trans ?_
    simp only [GR, hm, if_true, Int.cast_natCast]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((R : ℝ) + 1))]
    have hsum : |∑ k ∈ Ico 1 (2 * R + 2),
        let θ := Real.pi * k / (2 * R + 2 : ℕ)
        Real.sin (θ * (x + (R : ℝ) + 1)) * Real.sin (Real.pi * k / 2) *
          (Real.sinh (mu θ * ((R : ℝ) + 1 - R)) / Real.sinh (mu θ * ((R : ℝ) + 1)))| ≤
        ∑ k ∈ Ico 1 (2 * R + 2), (64 / ((R : ℝ) + 1)) * Real.exp (-(1 / 4 : ℝ) * k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      simp only [mem_Ico] at hk
      set θ : ℝ := Real.pi * k / (2 * R + 2 : ℕ)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ Real.pi := by
        have : (k : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hk.2.le
        dsimp [θ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos]
      have hμ_ge : (k : ℝ) / (2 * R + 2) ≤ mu θ := by
        have := mu_ge hθ0 hθ1
        have heq : θ / Real.pi = (k : ℝ) / (2 * R + 2) := by
          dsimp [θ]; push_cast; field_simp [Real.pi_ne_zero]
        linarith
      have hμ_pos : 0 < mu θ := lt_of_lt_of_le (by positivity) hμ_ge
      have hsh_pos : 0 < Real.sinh (mu θ * ((R : ℝ) + 1)) := Real.sinh_pos_iff.mpr (by positivity)
      have hsub1 : (R : ℝ) + 1 - (R : ℝ) = 1 := by ring
      dsimp only
      rw [hsub1, mul_one, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Real.sinh_pos_iff.mpr hμ_pos).le hsh_pos.le)]
      have hs1 : |Real.sin (θ * (x + (R : ℝ) + 1))| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin (Real.pi * k / 2)| ≤ 1 := Real.abs_sin_le_one _
      have hmul_k : ((k : ℝ) / (2 * (R : ℝ) + 2)) * ((R : ℝ) + 1) = (k : ℝ) / 2 := by
        have hR1 : (R : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hR1]
      have hmu_prod : (k : ℝ) / 2 ≤ mu θ * ((R : ℝ) + 1) := by
        nlinarith only [hμ_ge, hmul_k, show (0 : ℝ) < (R : ℝ) + 1 by positivity]
      have hsh_lo : Real.exp (mu θ * ((R : ℝ) + 1)) / 4 ≤ Real.sinh (mu θ * ((R : ℝ) + 1)) := by
        have hx : (1 / 2 : ℝ) ≤ mu θ * ((R : ℝ) + 1) := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
          linarith only [hmu_prod, hk1]
        rw [Real.sinh_eq]
        have he : Real.exp (-(mu θ * ((R : ℝ) + 1))) ≤ Real.exp (-1) * Real.exp (mu θ * ((R : ℝ) + 1)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx])
        have he1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
        nlinarith only [he, he1, Real.exp_pos (mu θ * ((R : ℝ) + 1))]
      have hsh_hi : Real.sinh (mu θ) ≤ 2 * θ := sinh_mu_le hθ0 hθ1
      have hfrac : Real.sinh (mu θ) / Real.sinh (mu θ * ((R : ℝ) + 1)) ≤
          (8 * θ) * Real.exp (-(k : ℝ) / 2) := by
        calc Real.sinh (mu θ) / Real.sinh (mu θ * ((R : ℝ) + 1))
            ≤ (2 * θ) / (Real.exp (mu θ * ((R : ℝ) + 1)) / 4) :=
              div_le_div₀ (by positivity) hsh_hi (by positivity) hsh_lo
          _ = (8 * θ) * Real.exp (-(mu θ * ((R : ℝ) + 1))) := by
              rw [Real.exp_neg]; field_simp; ring
          _ ≤ (8 * θ) * Real.exp (-(k : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hmu_prod])) (by positivity)
      have hθ_hi : θ ≤ 2 * (k : ℝ) / ((R : ℝ) + 1) := by
        dsimp [θ]; push_cast
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hR0 : 0 < (R : ℝ) + 1 := by positivity
        have hkp : 0 < (k : ℝ) * ((R : ℝ) + 1) := mul_pos hk_pos hR0
        rw [div_le_div_iff₀ (by linarith only [hR0]) hR0]
        nlinarith only [hpi, hkp]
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
    calc (1 / ((R : ℝ) + 1)) * _
        ≤ (1 / ((R : ℝ) + 1)) * ((64 / ((R : ℝ) + 1)) * (2 / (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))) (by positivity)
      _ = 512 / ((R : ℝ) + 1) ^ 2 := by
          have hR1 : (R : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hR1]; ring
  · rw [GR_off hm]; positivity

/-- Side wall harmonic measure bound: `0 ≤ GR R (±R, y) ≤ 2048 * y / (R + 1)^3`. -/
theorem GR_side_le {R : ℕ} (hR : 1 ≤ R) {y : ℤ} (hy : 1 ≤ y) :
    GR R (R, y) ≤ 2048 * (y : ℝ) / ((R : ℝ) + 1) ^ 3 := by
  by_cases hm : ((R : ℤ), y) ∈ box R
  · rw [GR_eq_GRy]
    simp only [box, mem_product, mem_Icc] at hm
    refine (le_abs_self _).trans ?_
    simp only [GRy, show ((R : ℤ), y) ∈ box R by simp [box, hm], if_true, Int.cast_abs, Int.cast_natCast]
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
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hφ0 : 0 ≤ φ := by positivity
      have hφ1 : φ ≤ Real.pi := by
        have : (j : ℝ) ≤ R + 1 := by exact_mod_cast hj.2.le
        dsimp [φ]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [Real.pi_pos]
      have hμ_ge : (j : ℝ) / ((R : ℝ) + 1) ≤ mu φ := by
        have := mu_ge hφ0 hφ1
        have heq : φ / Real.pi = (j : ℝ) / ((R : ℝ) + 1) := by
          dsimp [φ]; push_cast; field_simp [Real.pi_ne_zero]
        linarith
      have hμ_pos : 0 < mu φ := lt_of_lt_of_le (by positivity) hμ_ge
      have hsh_pos : 0 < Real.sinh (mu φ) := Real.sinh_pos_iff.mpr hμ_pos
      have hch_pos : 0 < Real.cosh (mu φ * (R + 1 : ℕ)) := Real.cosh_pos _
      have habsR : ((R + 1 : ℕ) : ℝ) - |(R : ℝ)| = 1 := by
        rw [abs_of_nonneg (Nat.cast_nonneg R)]; push_cast; ring
      dsimp only
      rw [habsR, mul_one, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hsh_pos.le (by positivity))]
      have hsimp : Real.sinh (mu φ) / (2 * Real.sinh (mu φ) * Real.cosh (mu φ * (R + 1 : ℕ))) =
          1 / (2 * Real.cosh (mu φ * (R + 1 : ℕ))) := by
        field_simp [hsh_pos.ne']
      rw [hsimp]
      have hch_lo : Real.exp (mu φ * (R + 1 : ℕ)) / 2 ≤ Real.cosh (mu φ * (R + 1 : ℕ)) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(mu φ * (R + 1 : ℕ)))]
      have hfrac : 1 / (2 * Real.cosh (mu φ * (R + 1 : ℕ))) ≤ Real.exp (-(j : ℝ)) := by
        have h1 : Real.exp (j : ℝ) ≤ Real.exp (mu φ * (R + 1 : ℕ)) := by
          apply Real.exp_le_exp.mpr; push_cast
          have hmul : ((j : ℝ) / ((R : ℝ) + 1)) * ((R : ℝ) + 1) = (j : ℝ) := by
            have hR1 : (R : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hR1]
          nlinarith only [hμ_ge, hmul, show (0 : ℝ) < (R : ℝ) + 1 by positivity]
        calc 1 / (2 * Real.cosh (mu φ * (R + 1 : ℕ)))
            ≤ 1 / Real.exp (mu φ * (R + 1 : ℕ)) :=
              one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
          _ ≤ 1 / Real.exp (j : ℝ) := one_div_le_one_div_of_le (Real.exp_pos _) h1
          _ = Real.exp (-(j : ℝ)) := by rw [one_div, Real.exp_neg]
      have hφ_hi : φ ≤ 4 * (j : ℝ) / ((R : ℝ) + 1) := by
        dsimp [φ]; push_cast
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hR0 : 0 < (R : ℝ) + 1 := by positivity
        have hjp : 0 < (j : ℝ) * ((R : ℝ) + 1) := mul_pos hj_pos hR0
        rw [div_le_div_iff₀ hR0 hR0]; nlinarith only [hpi, hjp]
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
              sq_le_sq' (by linarith only [hφ0, hφ_hi]) hφ_hi
            have hy_nn : (0 : ℝ) ≤ y := by exact_mod_cast (by omega : 0 ≤ y)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hy_nn) (Real.exp_pos _).le
        _ = (16 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * ((j : ℝ) ^ 2 * Real.exp (-(j : ℝ))) := by
            have hR1 : (R : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hR1]; ring
        _ ≤ (16 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * (16 * Real.exp (-(j : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hke (by positivity)
        _ = (256 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * Real.exp (-(1 / 2 : ℝ) * j) := by ring_nf
    rw [← Finset.mul_sum] at hsum
    have hg := geom_exp_bound (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (R + 1)
    calc (2 / ((R + 1 : ℕ) : ℝ)) * _
        ≤ (2 / ((R + 1 : ℕ) : ℝ)) * ((256 * (y : ℝ) / ((R : ℝ) + 1) ^ 2) * (2 / (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))) (by positivity)
      _ = 2048 * (y : ℝ) / ((R : ℝ) + 1) ^ 3 := by
          push_cast; field_simp; ring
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
      ∑ v ∈ box R, K (true, v.1 - 1, v.2 - 1) * u v := by
    simpa using hreindex (hedges S) (fun e => (e.2.1 + 1, e.2.2 + 1)) (fun v => (true, v.1 - 1, v.2 - 1))
      (fun e => K e * u (e.2.1 + 1, e.2.2 + 1))
      (fun e _ h => by rw [hu _ h, mul_zero])
      (by rintro ⟨x, y⟩ hp; simp only [box, mem_product, mem_Icc] at hp; simp only [hedges, mem_product, mem_singleton, mem_Icc, true_and, S]; omega)
      (by rintro ⟨x, y⟩ _; simp)
      (by rintro ⟨b, x, y⟩ he _; simp only [hedges, mem_product, mem_singleton] at he; simp [he.1])
  have hH2 : ∑ e ∈ hedges S, K e * u (e.2.1 + 1, e.2.2) =
      ∑ v ∈ box R, K (true, v.1 - 1, v.2) * u v := by
    simpa using hreindex (hedges S) (fun e => (e.2.1 + 1, e.2.2)) (fun v => (true, v.1 - 1, v.2))
      (fun e => K e * u (e.2.1 + 1, e.2.2))
      (fun e _ h => by rw [hu _ h, mul_zero])
      (by rintro ⟨x, y⟩ hp; simp only [box, mem_product, mem_Icc] at hp; simp only [hedges, mem_product, mem_singleton, mem_Icc, true_and, S]; omega)
      (by rintro ⟨x, y⟩ _; simp)
      (by rintro ⟨b, x, y⟩ he _; simp only [hedges, mem_product, mem_singleton] at he; simp [he.1])
  have hV1 : ∑ e ∈ vedges S, K e * u (e.2.1, e.2.2 + 1) =
      ∑ v ∈ box R, K (false, v.1, v.2 - 1) * u v := by
    simpa using hreindex (vedges S) (fun e => (e.2.1, e.2.2 + 1)) (fun v => (false, v.1, v.2 - 1))
      (fun e => K e * u (e.2.1, e.2.2 + 1))
      (fun e _ h => by rw [hu _ h, mul_zero])
      (by rintro ⟨x, y⟩ hp; simp only [box, mem_product, mem_Icc] at hp; simp only [vedges, mem_product, mem_singleton, mem_Icc, true_and, S]; omega)
      (by rintro ⟨x, y⟩ _; simp)
      (by rintro ⟨b, x, y⟩ he _; simp only [vedges, mem_product, mem_singleton] at he; simp [he.1])
  have hV2 : ∑ e ∈ vedges S, K e * u (e.2.1 + 1, e.2.2 + 1) =
      ∑ v ∈ box R, K (false, v.1 - 1, v.2 - 1) * u v := by
    simpa using hreindex (vedges S) (fun e => (e.2.1 + 1, e.2.2 + 1)) (fun v => (false, v.1 - 1, v.2 - 1))
      (fun e => K e * u (e.2.1 + 1, e.2.2 + 1))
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
  simp only [rgrad, lap, Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
  ring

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
  unfold pR
  split_ifs
  · exact GR_nonneg R _
  · exact GR_nonneg R _
  · exact GR_nonneg R _
  · exact le_rfl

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
    let S : ℤ := (R : ℤ) + 1
    have hdisj : Disjoint (hedges S) (vedges S) := by rw [disjoint_left]; simp [hedges, vedges]
    have hH : ∑ e ∈ hedges S, rgrad (GR R) e * rgrad fOut e =
        - ∑ x ∈ Icc (-(R : ℤ)) R, f (x, (R : ℤ) + 1) * GR R (x, R) := by
      have hterm : ∀ e ∈ hedges S, rgrad (GR R) e * rgrad fOut e =
          if e.2.2 = (R : ℤ) ∧ -(R : ℤ) ≤ e.2.1 + 1 ∧ e.2.1 + 1 ≤ R then
            - f (e.2.1 + 1, (R : ℤ) + 1) * GR R (e.2.1 + 1, R)
          else 0 := by
        rintro ⟨b, x, y⟩ he
        simp only [hedges, mem_product, mem_singleton, mem_Icc, S] at he
        rcases he with ⟨rfl, hx, hy⟩
        by_cases hcond : y = (R : ℤ) ∧ -(R : ℤ) ≤ x + 1 ∧ x + 1 ≤ (R : ℤ)
        · rcases hcond with ⟨rfl, hx1, hx2⟩
          have hnb : (x + 1, (R : ℤ) + 1) ∉ box R := by simp [box]
          have hm : (x + 1, (R : ℤ)) ∈ box R := by simp [box]; omega
          rw [if_pos ⟨rfl, hx1, hx2⟩]
          simp only [rgrad, fOut, hnb, hm, GR_off hnb, if_true, if_false]; ring
        · rw [if_neg hcond]
          by_cases hx' : -(R : ℤ) ≤ x + 1 ∧ x + 1 ≤ (R : ℤ)
          · have hyne : y ≠ (R : ℤ) := fun e => hcond ⟨e, hx'⟩
            by_cases hy0 : y = 0
            · subst hy0
              have hnb : (x + 1, (0 : ℤ)) ∉ box R := by simp [box]
              have hm : (x + 1, (1 : ℤ)) ∈ box R := by simp [box]; omega
              simp [rgrad, fOut, hnb, hm, GR_off hnb, hf0]
            · by_cases hyR1 : y = (R : ℤ) + 1
              · subst hyR1
                have m1 : (x + 1, (R : ℤ) + 1 + 1) ∉ box R := by simp [box]
                have m2 : (x + 1, (R : ℤ) + 1) ∉ box R := by simp [box]
                simp [rgrad, fOut, m1, m2, GR_off m1, GR_off m2]
              · have m1 : (x + 1, y + 1) ∈ box R := by simp [box]; omega
                have m2 : (x + 1, y) ∈ box R := by simp [box]; omega
                simp [rgrad, fOut, m1, m2]
          · have m1 : (x + 1, y + 1) ∉ box R := by simp [box]; omega
            have m2 : (x + 1, y) ∉ box R := by simp [box]; omega
            simp [rgrad, fOut, m1, m2, GR_off m1, GR_off m2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hbij : ∑ e ∈ (hedges S).filter (fun e => e.2.2 = (R : ℤ) ∧ -(R : ℤ) ≤ e.2.1 + 1 ∧ e.2.1 + 1 ≤ (R : ℤ)),
            (- f (e.2.1 + 1, (R : ℤ) + 1) * GR R (e.2.1 + 1, R)) =
          ∑ x ∈ Icc (-(R : ℤ)) R, (- f (x, (R : ℤ) + 1) * GR R (x, R)) := by
        refine Finset.sum_nbij' (fun e => e.2.1 + 1) (fun x => (true, x - 1, (R : ℤ)))
          ?_ ?_ ?_ ?_ ?_
        · intro e he; simp only [mem_filter, mem_Icc] at he ⊢; exact he.2.2
        · intro x hx
          simp only [mem_Icc] at hx
          simp only [mem_filter, hedges, mem_product, mem_singleton, mem_Icc, S]
          refine ⟨⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, trivial, by omega, by omega⟩
        · rintro ⟨b, x, y⟩ he
          simp only [mem_filter, hedges, mem_product, mem_singleton, S] at he
          exact Prod.ext he.1.1.symm (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · intro x _; simp
        · intro e _; simp
      rw [hbij]; simp [Finset.sum_neg_distrib]
    have hV : ∑ e ∈ vedges S, rgrad (GR R) e * rgrad fOut e =
        - ∑ y ∈ Icc (1 : ℤ) R, f ((R : ℤ) + 1, y) * GR R (R, y) -
        ∑ y ∈ Icc (1 : ℤ) R, f (-(R : ℤ) - 1, y) * GR R (-R, y) := by
      have hterm : ∀ e ∈ vedges S, rgrad (GR R) e * rgrad fOut e =
          (if e.2.1 = (R : ℤ) ∧ 1 ≤ e.2.2 + 1 ∧ e.2.2 + 1 ≤ (R : ℤ) then
            - f ((R : ℤ) + 1, e.2.2 + 1) * GR R (R, e.2.2 + 1)
          else 0) +
          (if e.2.1 = -(R : ℤ) - 1 ∧ 1 ≤ e.2.2 + 1 ∧ e.2.2 + 1 ≤ (R : ℤ) then
            - f (-(R : ℤ) - 1, e.2.2 + 1) * GR R (-R, e.2.2 + 1)
          else 0) := by
        rintro ⟨b, x, y⟩ he
        simp only [vedges, mem_product, mem_singleton, mem_Icc, S] at he
        rcases he with ⟨rfl, hx, hy⟩
        by_cases hy' : 1 ≤ y + 1 ∧ y + 1 ≤ (R : ℤ)
        · by_cases hR1 : x = (R : ℤ)
          · subst hR1
            have hne : (R : ℤ) ≠ -(R : ℤ) - 1 := by omega
            have hm : ((R : ℤ), y + 1) ∈ box R := by simp [box]; omega
            have hnb : ((R : ℤ) + 1, y + 1) ∉ box R := by simp [box]
            rw [if_pos ⟨rfl, hy'⟩, if_neg (fun h => hne h.1), add_zero]
            simp only [rgrad, fOut, hm, hnb, GR_off hnb, Bool.false_eq_true, if_true, if_false]; ring
          · by_cases hL1 : x = -(R : ℤ) - 1
            · subst hL1
              have hne : -(R : ℤ) - 1 ≠ (R : ℤ) := by omega
              have hnb : (-(R : ℤ) - 1, y + 1) ∉ box R := by simp [box]
              have hm : (-(R : ℤ), y + 1) ∈ box R := by simp [box]; omega
              rw [if_neg (fun h => hne h.1), if_pos ⟨rfl, hy'⟩, zero_add]
              simp only [rgrad, fOut, hm, hnb, GR_off hnb, Bool.false_eq_true, if_true, if_false,
                show -(R : ℤ) - 1 + 1 = -(R : ℤ) by omega]; ring
            · by_cases hR2 : x = (R : ℤ) + 1
              · subst hR2
                have m1 : ((R : ℤ) + 1, y + 1) ∉ box R := by simp [box]
                have m2 : ((R : ℤ) + 1 + 1, y + 1) ∉ box R := by simp [box]
                rw [if_neg (fun h => hR1 h.1), if_neg (fun h => hL1 h.1), add_zero]
                simp [rgrad, fOut, m1, m2, GR_off m1, GR_off m2]
              · have m1 : (x, y + 1) ∈ box R := by simp [box]; omega
                have m2 : (x + 1, y + 1) ∈ box R := by simp [box]; omega
                rw [if_neg (fun h => hR1 h.1), if_neg (fun h => hL1 h.1), add_zero]
                simp [rgrad, fOut, m1, m2]
        · have m1 : (x, y + 1) ∉ box R := by simp [box]; omega
          have m2 : (x + 1, y + 1) ∉ box R := by simp [box]; omega
          rw [if_neg (fun h => hy' h.2), if_neg (fun h => hy' h.2), add_zero]
          simp [rgrad, fOut, m1, m2, GR_off m1, GR_off m2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hR_sum : ∑ e ∈ (vedges S).filter (fun e => e.2.1 = (R : ℤ) ∧ 1 ≤ e.2.2 + 1 ∧ e.2.2 + 1 ≤ (R : ℤ)),
            (- f ((R : ℤ) + 1, e.2.2 + 1) * GR R (R, e.2.2 + 1)) =
          ∑ y ∈ Icc (1 : ℤ) R, (- f ((R : ℤ) + 1, y) * GR R (R, y)) := by
        refine Finset.sum_nbij' (fun e => e.2.2 + 1) (fun y => (false, (R : ℤ), y - 1))
          ?_ ?_ ?_ ?_ ?_
        · intro e he; simp only [mem_filter, mem_Icc] at he ⊢; exact he.2.2
        · intro y hy
          simp only [mem_Icc] at hy
          simp only [mem_filter, vedges, mem_product, mem_singleton, mem_Icc, S]
          refine ⟨⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, trivial, by omega, by omega⟩
        · rintro ⟨b, x, y⟩ he
          simp only [mem_filter, vedges, mem_product, mem_singleton, S] at he
          exact Prod.ext he.1.1.symm (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
        · intro y _; simp
        · intro e _; simp
      have hL_sum : ∑ e ∈ (vedges S).filter (fun e => e.2.1 = -(R : ℤ) - 1 ∧ 1 ≤ e.2.2 + 1 ∧ e.2.2 + 1 ≤ (R : ℤ)),
            (- f (-(R : ℤ) - 1, e.2.2 + 1) * GR R (-R, e.2.2 + 1)) =
          ∑ y ∈ Icc (1 : ℤ) R, (- f (-(R : ℤ) - 1, y) * GR R (-R, y)) := by
        refine Finset.sum_nbij' (fun e => e.2.2 + 1) (fun y => (false, -(R : ℤ) - 1, y - 1))
          ?_ ?_ ?_ ?_ ?_
        · intro e he; simp only [mem_filter, mem_Icc] at he ⊢; exact he.2.2
        · intro y hy
          simp only [mem_Icc] at hy
          simp only [mem_filter, vedges, mem_product, mem_singleton, mem_Icc, S]
          refine ⟨⟨trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, trivial, by omega, by omega⟩
        · rintro ⟨b, x, y⟩ he
          simp only [mem_filter, vedges, mem_product, mem_singleton, S] at he
          exact Prod.ext he.1.1.symm (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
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
      unfold rgrad; simp_rw [hf_eq]; split_ifs <;> ring
    rw [this]; ring
  linarith [h1, h2, h3, hadd]

end RotorLog
end
