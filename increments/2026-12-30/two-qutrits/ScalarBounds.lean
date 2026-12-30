import ConditionalBlocks
import SixKernel

/-! Zero-certificate Section 7 (`sec:scalar`) & `checks/constants.py` theorems of
`a22886/low-dim-ASEP-APPT`:
1. `elementary_B_L_462` and `elementary_A_bounds` (`checks/constants.py`: `kcap` elementary bounds).
2. `lem_hull` (`a22886` Lemma `lem:hull`, `eq:hull`): quartic majorization bound from the concave
   majorant using exact degree-4 polynomial identities (zero calculus needed!).
3. `lem_arm_marginal_scalar` (`a22886` Lemma `lem:arm-marginal`, `eq:arm-marginal`):
   `1 + 2z + z^2 - b^2 + (2a - (1-a)z)s - 2as^2 ≤ B(a)` (`B(a) = 8` on `a ≤ 2`, and
   `1 + a/(1-a) + a/2` on `0 ≤ a < 1`).
4. `lem_tail_scalar` & `lem_tail_wolkowicz_styan` (`a22886` Lemma `lem:tail`):
   lower bounds on `t^2 - Q'` and Wolkowicz–Styan bound on remaining eigenvalues.
5. `lem_nu_scalar` (`a22886` Lemma `lem:nu`, `checks/constants.py`):
   scalar arithmetic proving `N_3 < 0.95` from `Q'` lower bound + `lem_cap` + `lem:product`. -/

noncomputable section
open scoped BigOperators
namespace Qutrit.ScalarBounds
open Qutrit Qutrit.ConditionalBlocks Qutrit.Six

/-! ### 1. Elementary `kcap` constants (`checks/constants.py`) -/

/-- `Bstar g < 4.62` and `Lstar g < 4.62` for all `0.25 ≤ g ≤ 0.715` (`checks/constants.py`). -/
theorem elementary_B_L_462 {g : ℝ} (hg0 : 0.25 ≤ g) (hg1 : g ≤ 0.715) :
    Bstar g < 4.62 ∧ Lstar g < 4.62 := by
  have hg_pos : 0 < g := by linarith
  constructor
  · dsimp only [Bstar]; nlinarith
  · dsimp only [Lstar]
    have hmul : (1 + g ^ 2) * (4 + g + g⁻¹) / 2 < 4.62 ↔
        (1 + g ^ 2) * (g ^ 2 + 4 * g + 1) < 9.24 * g := by
      have h1 : (1 + g ^ 2) * (4 + g + g⁻¹) / 2 * (2 * g) =
          (1 + g ^ 2) * (g ^ 2 + 4 * g + 1) := by field_simp [hg_pos.ne']; ring
      constructor <;> intro h <;> nlinarith [h1, hg_pos]
    rw [hmul]
    have hid : (1 + g ^ 2) * (g ^ 2 + 4 * g + 1) - 9.24 * g =
        (g - 0.25) * (g - 0.715) * (g ^ 2 + 4.965 * g + 6.612475) +
        (0.253544625 * g - 0.18197990625) := by ring
    have hprod_le : (g - 0.25) * (g - 0.715) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hQ_pos : 0 < g ^ 2 + 4.965 * g + 6.612475 := by nlinarith
    have hterm1 : (g - 0.25) * (g - 0.715) * (g ^ 2 + 4.965 * g + 6.612475) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hprod_le hQ_pos.le
    linarith

/-- For `p ∈ [1/2, 1)`, `g^2 = (1-p)/p`, the `A_*` bound `2 + (p/(1-p) + (1-p)/p)/2`
is monotone nondecreasing in `p`. -/
theorem Astar_p_mono {p₁ p₂ : ℝ} (h1 : 1 / 2 ≤ p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ < 1) :
    2 + (p₁ / (1 - p₁) + (1 - p₁) / p₁) / 2 ≤ 2 + (p₂ / (1 - p₂) + (1 - p₂) / p₂) / 2 := by
  have hp1 : 0 < p₁ := by linarith
  have hp2 : 0 < p₂ := by linarith
  have hq1 : 0 < 1 - p₁ := by linarith
  have hq2 : 0 < 1 - p₂ := by linarith
  have hdiff : (p₂ / (1 - p₂) + (1 - p₂) / p₂) - (p₁ / (1 - p₁) + (1 - p₁) / p₁) =
      (p₂ - p₁) * (p₁ + p₂ - 1) / (p₁ * p₂ * (1 - p₁) * (1 - p₂)) := by
    field_simp [hp1.ne', hp2.ne', hq1.ne', hq2.ne']; ring
  have hnn : 0 ≤ (p₂ - p₁) * (p₁ + p₂ - 1) / (p₁ * p₂ * (1 - p₁) * (1 - p₂)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-- Exact `checks/constants.py` thresholds for `A_*` at `p = 0.83, 0.84, 0.858, 0.88`. -/
theorem elementary_A_bounds :
    (2 + (0.83 / (1 - 0.83) + (1 - 0.83) / 0.83) / 2 : ℝ) < 4.62 ∧
    (2 + (0.84 / (1 - 0.84) + (1 - 0.84) / 0.84) / 2 : ℝ) < 4.855 ∧
    (2 + (0.858 / (1 - 0.858) + (1 - 0.858) / 0.858) / 2 : ℝ) < 5.2 ∧
    (2 + (0.88 / (1 - 0.88) + (1 - 0.88) / 0.88) / 2 : ℝ) < 6.3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

private theorem sum_univ_nine {α : Type} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl

/-! ### 2. Quartic majorization bound (`a22886` Lemma `lem:hull`, `eq:hull`) -/

def phi (x : ℝ) : ℝ := (3 / 2) * x ^ 2 - x ^ 4
def phiDeriv (x : ℝ) : ℝ := 3 * x - 4 * x ^ 3

/-- Exact convexity of `φ(x) = 3/2 x^2 - x^4` on `[-1/2, 1/2]`. -/
theorem phi_sub_tangent_nonneg {x y : ℝ}
    (hx0 : -1 / 2 ≤ x) (hx1 : x ≤ 1 / 2) (hy0 : -1 / 2 ≤ y) (hy1 : y ≤ 1 / 2) :
    phiDeriv y * (x - y) ≤ phi x - phi y := by
  have hid : phi x - phi y - phiDeriv y * (x - y) =
      (x - y) ^ 2 * (3 / 2 - (x ^ 2 + 2 * x * y + 3 * y ^ 2)) := by
    dsimp only [phi, phiDeriv]; ring
  have h1 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : y ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : 2 * x * y ≤ 1 / 2 := by nlinarith [sq_nonneg (x - y)]
  have hfac : 0 ≤ 3 / 2 - (x ^ 2 + 2 * x * y + 3 * y ^ 2) := by linarith
  have hnn : 0 ≤ (x - y) ^ 2 * (3 / 2 - (x ^ 2 + 2 * x * y + 3 * y ^ 2)) :=
    mul_nonneg (sq_nonneg _) hfac
  linarith

/-- Monotonicity of `φ'(x) = 3x - 4x^3` on `[-1/2, 1/2]`. -/
theorem phiDeriv_mono {x y : ℝ}
    (hx0 : -1 / 2 ≤ x) (hx1 : x ≤ 1 / 2) (hy0 : -1 / 2 ≤ y) (hy1 : y ≤ 1 / 2) (hxy : x ≤ y) :
    phiDeriv x ≤ phiDeriv y := by
  have hid : phiDeriv y - phiDeriv x = (y - x) * (3 - 4 * (x ^ 2 + x * y + y ^ 2)) := by
    dsimp only [phiDeriv]; ring
  have h1 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : y ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : x * y ≤ 1 / 4 := by nlinarith [sq_nonneg (x - y)]
  have hnn : 0 ≤ (y - x) * (3 - 4 * (x ^ 2 + x * y + y ^ 2)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Concavity of `φ(x) = 3/2 x^2 - x^4` on `[1/2, ∞)`: for `1/2 ≤ a ≤ x ≤ c`,
`φ x` lies above the secant chord joining `(a, φ a)` and `(c, φ c)`. -/
theorem phi_concave_ge_half {a x c : ℝ} (ha : 1 / 2 ≤ a) (hax : a ≤ x) (hxc : x ≤ c) :
    (c - x) * phi a + (x - a) * phi c ≤ (c - a) * phi x := by
  have hid : (c - a) * phi x - ((c - x) * phi a + (x - a) * phi c) =
      (c - a) * (x - a) * (c - x) * (a ^ 2 + c ^ 2 + x ^ 2 + a * c + a * x + c * x - 3 / 2) := by
    dsimp only [phi]; ring
  have hfac : 0 ≤ a ^ 2 + c ^ 2 + x ^ 2 + a * c + a * x + c * x - 3 / 2 := by nlinarith
  have hnn : 0 ≤ (c - a) * (x - a) * (c - x) *
      (a ^ 2 + c ^ 2 + x ^ 2 + a * c + a * x + c * x - 3 / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hfac
  linarith

/-- `a22886` Lemma `lem:hull` (`eq:hull`):
If `u, b : Fin 9 → ℝ` satisfy `∑ u = ∑ b`, partial-sum majorization `∑_{i ≤ j} u i ≤ ∑_{i ≤ j} b i`
for all `j : Fin 9`, `b` nondecreasing with `|b i| ≤ 1/2` for `i ≤ 7`, `-1/2 ≤ u 0`, `u 7 ≤ 1/2`,
`u` nondecreasing, and `u 8 ≤ Mbar`, then:
1. `∑ b i ^ 2 ≤ ∑ u i ^ 2`,
2. `∑ u i ^ 4 ≤ ∑ b i ^ 4 + (3 / 2) * (∑ u i ^ 2 - ∑ b i ^ 2) +
     max 0 (phi (b 8) + phiDeriv (b 7) * (Mbar - b 8) - phi Mbar)`. -/
theorem lem_hull {u b : Fin 9 → ℝ} {Mbar : ℝ}
    (hsum : ∑ i : Fin 9, u i = ∑ i : Fin 9, b i)
    (hmaj : ∀ j : Fin 9, ∑ i ∈ Finset.univ.filter (· ≤ j), u i ≤
      ∑ i ∈ Finset.univ.filter (· ≤ j), b i)
    (hu_mono : Monotone u) (hb_mono : Monotone b)
    (hu0 : -1 / 2 ≤ u 0) (hu7 : u 7 ≤ 1 / 2) (hu8 : u 8 ≤ Mbar)
    (hb0 : -1 / 2 ≤ b 0) (hb7 : b 7 ≤ 1 / 2) :
    (∑ i : Fin 9, b i ^ 2 ≤ ∑ i : Fin 9, u i ^ 2) ∧
    (∑ i : Fin 9, u i ^ 4 ≤
      ∑ i : Fin 9, b i ^ 4 + (3 / 2) * ((∑ i : Fin 9, u i ^ 2) - (∑ i : Fin 9, b i ^ 2)) +
      max 0 (phi (b 8) + phiDeriv (b 7) * (Mbar - b 8) - phi Mbar)) := by
  let S (j : Fin 9) : ℝ := ∑ i ∈ Finset.univ.filter (· ≤ j), (u i - b i)
  have hS_le (j : Fin 9) : S j ≤ 0 := by
    dsimp only [S]; rw [Finset.sum_sub_distrib]; linarith [hmaj j]
  have hS8 : S 8 = 0 := by
    have hfilt : Finset.univ.filter (· ≤ (8 : Fin 9)) = Finset.univ := by
      ext i; simp [Fin.le_iff_val_le_val]; omega
    dsimp only [S]; rw [hfilt, Finset.sum_sub_distrib, hsum, sub_self]
  have hS_step : ∀ j : Fin 8, u j.succ - b j.succ = S j.succ - S j.castSucc := by
    intro j
    have hdisj : Finset.univ.filter (· ≤ j.succ) =
        insert j.succ (Finset.univ.filter (· ≤ j.castSucc)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
    have hnotmem : j.succ ∉ Finset.univ.filter (· ≤ j.castSucc) := by
      simp [Fin.le_iff_val_le_val]
    dsimp only [S]; rw [hdisj, Finset.sum_insert hnotmem]; ring
  have hS0 : u 0 - b 0 = S 0 := by
    have hfilt : Finset.univ.filter (· ≤ (0 : Fin 9)) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    dsimp only [S]; rw [hfilt, Finset.sum_singleton]
  have hS7 : S 7 = -(u 8 - b 8) := by
    have h := hS_step 7
    have h7s : (7 : Fin 8).succ = (8 : Fin 9) := rfl
    have h7c : (7 : Fin 8).castSucc = (7 : Fin 9) := rfl
    rw [h7s, h7c, hS8] at h; linarith
  have hb8_le_u8 : b 8 ≤ u 8 := by linarith [hS_le 7, hS7]
  -- Part 1: `∑ b_i^2 ≤ ∑ u_i^2` via `u_i^2 - b_i^2 ≥ 2 b_i (u_i - b_i)` + summation by parts!
  have hsq : ∑ i : Fin 9, b i ^ 2 ≤ ∑ i : Fin 9, u i ^ 2 := by
    have h1 : ∑ i : Fin 9, (2 * b i) * (u i - b i) ≤ ∑ i : Fin 9, (u i ^ 2 - b i ^ 2) :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - b i)]
    have hparts : ∑ i : Fin 9, (2 * b i) * (u i - b i) =
        (2 * b 8) * S 8 + ∑ j : Fin 8, (2 * b j.castSucc - 2 * b j.succ) * S j.castSucc := by
      rw [sum_univ_nine, Fin.sum_univ_eight]
      have s0 : u 0 - b 0 = S 0 := hS0
      have s1 : u 1 - b 1 = S 1 - S 0 := hS_step 0
      have s2 : u 2 - b 2 = S 2 - S 1 := hS_step 1
      have s3 : u 3 - b 3 = S 3 - S 2 := hS_step 2
      have s4 : u 4 - b 4 = S 4 - S 3 := hS_step 3
      have s5 : u 5 - b 5 = S 5 - S 4 := hS_step 4
      have s6 : u 6 - b 6 = S 6 - S 5 := hS_step 5
      have s7 : u 7 - b 7 = S 7 - S 6 := hS_step 6
      have s8 : u 8 - b 8 = S 8 - S 7 := hS_step 7
      change 2 * b 0 * (u 0 - b 0) + 2 * b 1 * (u 1 - b 1) + 2 * b 2 * (u 2 - b 2) +
          2 * b 3 * (u 3 - b 3) + 2 * b 4 * (u 4 - b 4) + 2 * b 5 * (u 5 - b 5) +
          2 * b 6 * (u 6 - b 6) + 2 * b 7 * (u 7 - b 7) + 2 * b 8 * (u 8 - b 8) =
          2 * b 8 * S 8 +
            ((2 * b 0 - 2 * b 1) * S 0 + (2 * b 1 - 2 * b 2) * S 1 +
             (2 * b 2 - 2 * b 3) * S 2 + (2 * b 3 - 2 * b 4) * S 3 +
             (2 * b 4 - 2 * b 5) * S 4 + (2 * b 5 - 2 * b 6) * S 5 +
             (2 * b 6 - 2 * b 7) * S 6 + (2 * b 7 - 2 * b 8) * S 7)
      rw [s0, s1, s2, s3, s4, s5, s6, s7, s8]; ring
    have hnonneg : 0 ≤ ∑ j : Fin 8, (2 * b j.castSucc - 2 * b j.succ) * S j.castSucc :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg_of_nonpos_of_nonpos (by linarith [hb_mono (Fin.castSucc_le_succ j)]) (hS_le _)
    rw [Finset.sum_sub_distrib] at h1
    rw [hparts, hS8, mul_zero, zero_add] at h1
    linarith
  refine ⟨hsq, ?_⟩
  -- Part 2: `∑ (φ u_i - φ b_i) ≥ -max 0 (φ(b 8) + φ'(b 7)*(Mbar - b 8) - φ(Mbar))`!
  have h8sum : -phiDeriv (b 7) * (u 8 - b 8) ≤
      ∑ i : Fin 8, (phi (u i.castSucc) - phi (b i.castSucc)) := by
    have hpt : ∀ i : Fin 8,
        phiDeriv (b i.castSucc) * (u i.castSucc - b i.castSucc) ≤
          phi (u i.castSucc) - phi (b i.castSucc) := by
      intro i
      have hi0 : (0 : Fin 9) ≤ i.castSucc := Fin.zero_le _
      have hi7 : i.castSucc ≤ (7 : Fin 9) := by
        rw [Fin.le_iff_val_le_val]; exact Nat.le_of_lt_succ i.isLt
      exact phi_sub_tangent_nonneg (hu0.trans (hu_mono hi0)) ((hu_mono hi7).trans hu7)
        (hb0.trans (hb_mono hi0)) ((hb_mono hi7).trans hb7)
    have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    have hparts : ∑ i : Fin 8, phiDeriv (b i.castSucc) * (u i.castSucc - b i.castSucc) =
        phiDeriv (b 7) * S 7 +
        ∑ j : Fin 7, (phiDeriv (b ⟨j.val, by omega⟩) - phiDeriv (b ⟨j.val + 1, by omega⟩)) *
          S ⟨j.val, by omega⟩ := by
      rw [Fin.sum_univ_eight, Fin.sum_univ_seven]
      have s0 : u 0 - b 0 = S 0 := hS0
      have s1 : u 1 - b 1 = S 1 - S 0 := hS_step 0
      have s2 : u 2 - b 2 = S 2 - S 1 := hS_step 1
      have s3 : u 3 - b 3 = S 3 - S 2 := hS_step 2
      have s4 : u 4 - b 4 = S 4 - S 3 := hS_step 3
      have s5 : u 5 - b 5 = S 5 - S 4 := hS_step 4
      have s6 : u 6 - b 6 = S 6 - S 5 := hS_step 5
      have s7 : u 7 - b 7 = S 7 - S 6 := hS_step 6
      change phiDeriv (b 0) * (u 0 - b 0) + phiDeriv (b 1) * (u 1 - b 1) +
          phiDeriv (b 2) * (u 2 - b 2) + phiDeriv (b 3) * (u 3 - b 3) +
          phiDeriv (b 4) * (u 4 - b 4) + phiDeriv (b 5) * (u 5 - b 5) +
          phiDeriv (b 6) * (u 6 - b 6) + phiDeriv (b 7) * (u 7 - b 7) =
          phiDeriv (b 7) * S 7 +
            ((phiDeriv (b 0) - phiDeriv (b 1)) * S 0 + (phiDeriv (b 1) - phiDeriv (b 2)) * S 1 +
             (phiDeriv (b 2) - phiDeriv (b 3)) * S 2 + (phiDeriv (b 3) - phiDeriv (b 4)) * S 3 +
             (phiDeriv (b 4) - phiDeriv (b 5)) * S 4 + (phiDeriv (b 5) - phiDeriv (b 6)) * S 5 +
             (phiDeriv (b 6) - phiDeriv (b 7)) * S 6)
      rw [s0, s1, s2, s3, s4, s5, s6, s7]; ring
    have hnn : 0 ≤ ∑ j : Fin 7,
        (phiDeriv (b ⟨j.val, by omega⟩) - phiDeriv (b ⟨j.val + 1, by omega⟩)) *
          S ⟨j.val, by omega⟩ := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg_of_nonpos_of_nonpos ?_ (hS_le _)
      have hle : (⟨j.val, by omega⟩ : Fin 9) ≤ ⟨j.val + 1, by omega⟩ := by
        simp only [Fin.le_iff_val_le_val]; omega
      have hj7 : (⟨j.val + 1, by omega⟩ : Fin 9) ≤ (7 : Fin 9) := by
        simp only [Fin.le_iff_val_le_val]; exact j.isLt
      have hdm := phiDeriv_mono
        (hb0.trans (hb_mono (Fin.zero_le _)))
        ((hb_mono (hle.trans hj7)).trans hb7)
        (hb0.trans (hb_mono (Fin.zero_le _)))
        ((hb_mono hj7).trans hb7)
        (hb_mono hle)
      linarith
    rw [hparts, hS7] at hsum_pt
    linarith
  -- Bound the endpoint function `g(x) = phi x - phi (b 8) - phiDeriv (b 7) * (x - b 8)` on `[b 8, Mbar]`!
  let g (x : ℝ) : ℝ := phi x - phi (b 8) - phiDeriv (b 7) * (x - b 8)
  have hg_ge : min 0 (g Mbar) ≤ g (u 8) := by
    have hb7_lo : -1 / 2 ≤ b 7 := hb0.trans (hb_mono (Fin.zero_le _))
    have hb7_le_b8 : b 7 ≤ b 8 := hb_mono (by decide)
    by_cases hu8_half : u 8 ≤ 1 / 2
    · -- On `[b 8, 1/2]`, `φ(u 8) - φ(b 8) ≥ φ'(b 8) * (u 8 - b 8) ≥ φ'(b 7) * (u 8 - b 8)`!
      have h1 := phi_sub_tangent_nonneg (hb7_lo.trans (hb7_le_b8.trans hb8_le_u8)) hu8_half
        (hb7_lo.trans hb7_le_b8) (hb8_le_u8.trans hu8_half)
      have h2 := phiDeriv_mono hb7_lo hb7 (hb7_lo.trans hb7_le_b8) (hb8_le_u8.trans hu8_half) hb7_le_b8
      have hpos : 0 ≤ g (u 8) := by
        dsimp only [g]; nlinarith [h1, h2, hb8_le_u8]
      exact (min_le_left _ _).trans hpos
    · push Not at hu8_half
      -- `u 8 > 1/2`, so `u 8 ∈ [max (b 8) (1/2), Mbar]`, where `g` is concave!
      let a0 : ℝ := max (b 8) (1 / 2)
      have ha0_half : 1 / 2 ≤ a0 := le_max_right _ _
      have ha0_le_u8 : a0 ≤ u 8 := max_le hb8_le_u8 hu8_half.le
      have hga0 : 0 ≤ g a0 := by
        by_cases hb8_half : b 8 ≤ 1 / 2
        · have ha0_eq : a0 = 1 / 2 := max_eq_right hb8_half
          rw [ha0_eq]
          have h1 := phi_sub_tangent_nonneg (by norm_num) (le_refl _) (hb7_lo.trans hb7_le_b8) hb8_half
          have h2 := phiDeriv_mono hb7_lo hb7 (hb7_lo.trans hb7_le_b8) hb8_half hb7_le_b8
          dsimp only [g]; nlinarith [h1, h2, hb8_half]
        · have ha0_eq : a0 = b 8 := max_eq_left (le_of_not_ge hb8_half)
          rw [ha0_eq]; dsimp only [g]; ring_nf; linarith
      -- By concavity of `φ` (hence of `g`) on `[a0, Mbar]`:
      -- `(Mbar - a0) * g (u 8) ≥ (Mbar - u 8) * g a0 + (u 8 - a0) * g Mbar`!
      have hconc := phi_concave_ge_half ha0_half ha0_le_u8 hu8
      have hg_conc : (Mbar - u 8) * g a0 + (u 8 - a0) * g Mbar ≤ (Mbar - a0) * g (u 8) := by
        dsimp only [g]; linarith
      by_cases hM_eq : Mbar = a0
      · have hu8_eq : u 8 = a0 := by linarith
        rw [hu8_eq]; exact (min_le_left _ _).trans hga0
      · have hM_pos : 0 < Mbar - a0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hM_eq).symm
        have hm1 : min 0 (g Mbar) ≤ g a0 := (min_le_left _ _).trans hga0
        have hm2 : min 0 (g Mbar) ≤ g Mbar := min_le_right _ _
        have hcomb : (Mbar - a0) * min 0 (g Mbar) ≤ (Mbar - u 8) * g a0 + (u 8 - a0) * g Mbar := by
          have : (Mbar - a0) * min 0 (g Mbar) =
              (Mbar - u 8) * min 0 (g Mbar) + (u 8 - a0) * min 0 (g Mbar) := by ring
          rw [this]
          exact add_le_add (mul_le_mul_of_nonneg_left hm1 (by linarith))
            (mul_le_mul_of_nonneg_left hm2 (by linarith))
        exact le_of_mul_le_mul_left (hcomb.trans hg_conc) hM_pos
  -- Combine `h8sum` and `hg_ge`:
  have hphi_tot : ∑ i : Fin 9, (phi (u i) - phi (b i)) =
      (∑ i : Fin 8, (phi (u i.castSucc) - phi (b i.castSucc))) + (phi (u 8) - phi (b 8)) :=
    Fin.sum_univ_castSucc (fun i : Fin 9 => phi (u i) - phi (b i))
  have hphi_ge : min 0 (g Mbar) ≤ ∑ i : Fin 9, (phi (u i) - phi (b i)) := by
    rw [hphi_tot]; dsimp only [g] at hg_ge; linarith
  have hphi_expand : ∑ i : Fin 9, (phi (u i) - phi (b i)) =
      (3 / 2) * ((∑ i : Fin 9, u i ^ 2) - (∑ i : Fin 9, b i ^ 2)) -
      ((∑ i : Fin 9, u i ^ 4) - (∑ i : Fin 9, b i ^ 4)) := by
    simp only [phi, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hneg_min : -min 0 (g Mbar) = max 0 (phi (b 8) + phiDeriv (b 7) * (Mbar - b 8) - phi Mbar) := by
    have hgm : -g Mbar = phi (b 8) + phiDeriv (b 7) * (Mbar - b 8) - phi Mbar := by dsimp only [g]; ring
    rw [← hgm]
    by_cases h : g Mbar ≤ 0
    · rw [min_eq_right h, max_eq_right (by linarith)]
    · rw [min_eq_left (le_of_not_ge h), max_eq_left (by linarith)]; ring
  linarith

/-! ### 3. Stronger arm marginal bound (`a22886` Lemma `lem:arm-marginal`, `eq:arm-marginal`) -/

/-- Pure scalar proof of `a22886` Lemma `lem:arm-marginal` (`eq:arm-marginal`):
for `0 ≤ a ≤ 2`, `0 ≤ b ≤ 2`, `0 ≤ z`, `z^2 ≤ a * b^2`, `-1 ≤ s ≤ 1 - b`:
- `1 + 2z + z^2 - b^2 + (2a - (1-a)z)s - 2as^2 ≤ 8`, and
- if `a < 1`, `1 + 2z + z^2 - b^2 + (2a - (1-a)z)s - 2as^2 ≤ 1 + a/(1-a) + a/2`. -/
theorem lem_arm_marginal_scalar {a b z s : ℝ}
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hz0 : 0 ≤ z) (hzb : z ^ 2 ≤ a * b ^ 2) (hs_lo : -1 ≤ s) (hs_hi : s ≤ 1 - b) :
    (1 + 2 * z + z ^ 2 - b ^ 2 + (2 * a - (1 - a) * z) * s - 2 * a * s ^ 2 ≤ 8) ∧
    (a < 1 → 1 + 2 * z + z ^ 2 - b ^ 2 + (2 * a - (1 - a) * z) * s - 2 * a * s ^ 2 ≤
      1 + a / (1 - a) + a / 2) := by
  have hlt1 : a < 1 →
      1 + 2 * z + z ^ 2 - b ^ 2 + (2 * a - (1 - a) * z) * s - 2 * a * s ^ 2 ≤
        1 + a / (1 - a) + a / 2 := by
    intro ha1
    have h1a : 0 < 1 - a := by linarith
    by_cases ha_eq : a = 0
    · subst ha_eq
      have hz_eq : z = 0 := by nlinarith
      subst hz_eq; nlinarith [sq_nonneg b]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
      have hzb' : z ^ 2 / a ≤ b ^ 2 := (div_le_iff₀ ha_pos).mpr (by linarith [hzb])
      -- Bound `-(1-a)/a * z^2 + (2 - (1-a)*s) * z + 2*a*s - 2*a*s^2`!
      by_cases hs0 : 0 ≤ s
      · -- `s ≥ 0`: discard `-(1-a) z s ≤ 0` and complete both squares separately!
        have hcross : -(1 - a) * z * s ≤ 0 := by
          have := mul_nonneg (mul_nonneg h1a.le hz0) hs0; linarith
        have hquad_z : 2 * z - (1 - a) / a * z ^ 2 ≤ a / (1 - a) := by
          have hsq : 0 ≤ (z * (1 - a) - a) ^ 2 := sq_nonneg _
          have h1 : (2 * z - (1 - a) / a * z ^ 2) * (a * (1 - a)) =
              a ^ 2 - (z * (1 - a) - a) ^ 2 := by field_simp [ha_pos.ne']; ring
          have h2 : a / (1 - a) * (a * (1 - a)) = a ^ 2 := by field_simp [h1a.ne']
          exact le_of_mul_le_mul_right (by linarith [h1, h2, hsq]) (mul_pos ha_pos h1a)
        have hquad_s : 2 * a * s - 2 * a * s ^ 2 ≤ a / 2 := by
          nlinarith [sq_nonneg (s - 1 / 2), ha0]
        have hbd : z ^ 2 - b ^ 2 ≤ -((1 - a) / a) * z ^ 2 := by
          have : z ^ 2 - z ^ 2 / a = -((1 - a) / a) * z ^ 2 := by field_simp [ha_pos.ne']; ring
          linarith
        nlinarith [hcross, hquad_z, hquad_s, hbd]
      · -- `s < 0`: maximize in `z` first (`2z - (1-a)zs - ((1-a)/a) z^2 ≤ a/(1-a) * (1 - (1-a)s/2)^2`)!
        push Not at hs0
        have hbd : z ^ 2 - b ^ 2 ≤ -((1 - a) / a) * z ^ 2 := by
          have : z ^ 2 - z ^ 2 / a = -((1 - a) / a) * z ^ 2 := by field_simp [ha_pos.ne']; ring
          linarith
        have hquad_z : (2 - (1 - a) * s) * z - (1 - a) / a * z ^ 2 ≤
            a / (1 - a) + a * (-s) + a * (1 - a) / 4 * s ^ 2 := by
          have hsq : 0 ≤ (2 * (1 - a) * z - a * (2 - (1 - a) * s)) ^ 2 := sq_nonneg _
          have h1 : ((2 - (1 - a) * s) * z - (1 - a) / a * z ^ 2) * (4 * a * (1 - a)) =
              a ^ 2 * (2 - (1 - a) * s) ^ 2 - (2 * (1 - a) * z - a * (2 - (1 - a) * s)) ^ 2 := by
            field_simp [ha_pos.ne']; ring
          have h2 : (a / (1 - a) + a * (-s) + a * (1 - a) / 4 * s ^ 2) * (4 * a * (1 - a)) =
              a ^ 2 * (2 - (1 - a) * s) ^ 2 := by
            field_simp [h1a.ne']; ring
          nlinarith [mul_pos ha_pos h1a]
        -- Now remaining `s`-terms: `a * s + (a*(1-a)/4 - 2*a) * s^2 ≤ 0 ≤ a / 2` since `s < 0`!
        have hs_rem : a * s + (a * (1 - a) / 4 - 2 * a) * s ^ 2 ≤ a / 2 := by
          have h1 : a * s ≤ 0 := by nlinarith
          have h2 : a * (1 - a) / 4 - 2 * a ≤ 0 := by nlinarith
          nlinarith [sq_nonneg s]
        nlinarith [hbd, hquad_z, hs_rem]
  refine ⟨?_, hlt1⟩
  -- Bound `≤ 8` for all `0 ≤ a ≤ 2`:
  by_cases ha1 : a ≤ 1
  · -- `a ≤ 1`: `z ≤ b ≤ 2`, `z^2 - b^2 ≤ 0`, `2a s - 2a s^2 ≤ a/2 ≤ 1/2`, `-(1-a) z s ≤ (1-a)*2*1`!
    have hzb_lin : z ≤ b := by nlinarith [sq_nonneg (z - b)]
    have h1 : z ^ 2 - b ^ 2 ≤ 0 := by nlinarith
    have h2 : 2 * z ≤ 4 := by linarith
    have h3 : 2 * a * s - 2 * a * s ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have h4 : -(1 - a) * z * s ≤ 2 := by
      have hz2 : z ≤ 2 := by linarith
      have h1a : 0 ≤ 1 - a := by linarith
      have hns : -s ≤ 1 := by linarith
      nlinarith [mul_nonneg h1a hz0]
    linarith
  · -- `1 < a ≤ 2`: `z ≤ √2 * b < 1.5 * b`, `z^2 - b^2 ≤ b^2`!
    push Not at ha1
    have h2z : 2 * z ≤ 3 * b := by
      have h1 : (2 * z) ^ 2 ≤ (3 * b) ^ 2 := by nlinarith
      nlinarith
    have hz2 : z ^ 2 - b ^ 2 ≤ b ^ 2 := by nlinarith
    by_cases hb1 : b ≤ 1
    · -- `b ≤ 1`: `1 + 3b + b^2 ≤ 5`, and `(2a + (a-1)z)s - 2a s^2 ≤ (2a + 1.5) * ...`!
      have hlin : (2 * a - (1 - a) * z) * s - 2 * a * s ^ 2 ≤ 3 := by
        have hpos : 0 ≤ 2 * a - (1 - a) * z := by nlinarith
        have hub : 2 * a - (1 - a) * z ≤ 2 * a + 3 / 2 := by nlinarith
        have hsq : 0 ≤ (4 * a * s - (2 * a - (1 - a) * z)) ^ 2 := sq_nonneg _
        have hcap : (2 * a - (1 - a) * z) ^ 2 ≤ 24 * a := by nlinarith [sq_nonneg (a - 2)]
        nlinarith
      nlinarith
    · -- `1 < b ≤ 2`: `s ≤ 1 - b < 0`, so `2a - (1-a)z ≥ 2a > 0` implies `(2a - (1-a)z)s ≤ 2a(1-b) ≤ 2(1-b)`!
      push Not at hb1
      have hs_neg : s ≤ 1 - b := hs_hi
      have hcoef : 2 ≤ 2 * a - (1 - a) * z := by nlinarith
      have hterm_s : (2 * a - (1 - a) * z) * s ≤ 2 * (1 - b) := by nlinarith
      have hsq_s : -2 * a * s ^ 2 ≤ -2 * (b - 1) ^ 2 := by
        have : (b - 1) ^ 2 ≤ s ^ 2 := by nlinarith
        nlinarith
      nlinarith

/-! ### 4. Tail remaining-squares and Wolkowicz–Styan bounds (`a22886` Lemma `lem:tail`) -/

/-- `a22886` Lemma `lem:tail`: lower bounds on `t^2 - ∑ w_i^4` from a single eigenvalue `w k`
with `a0 ≤ (w k)^2 ≤ a1`, `t_lo ≤ ∑ w_i^2`, and all other `(w j)^2 ≤ y`. -/
theorem lem_tail_scalar {w : Fin 9 → ℝ} {k : Fin 9} {t_lo a0 a1 y : ℝ}
    (ht_lo : t_lo ≤ ∑ i : Fin 9, w i ^ 2)
    (ha0 : a0 ≤ w k ^ 2) (ha1 : w k ^ 2 ≤ a1)
    (hy : ∀ j : Fin 9, j ≠ k → w j ^ 2 ≤ y) (hymax : ∀ j : Fin 9, w j ^ 2 ≤ a1) :
    let t := ∑ i : Fin 9, w i ^ 2
    let Q' := ∑ i : Fin 9, w i ^ 4
    (t * (t - a1) ≤ t ^ 2 - Q') ∧
    (2 * min (a0 * (t - a0)) (a1 * (t - a1)) + max 0 (t_lo - a1) * max 0 (t_lo - a1 - y) ≤
      t ^ 2 - Q') := by
  intro t Q'
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have hQ' : Q' ≤ a1 * t := by
      dsimp only [Q', t]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : w i ^ 4 = w i ^ 2 * w i ^ 2 := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right (hymax i) (sq_nonneg _)
    nlinarith
  · let x := w k ^ 2
    let rest := Finset.univ.erase k
    let b := ∑ j ∈ rest, w j ^ 2
    have ht_eq : t = x + b := by
      dsimp only [t, x, b, rest]
      exact (Finset.add_sum_erase Finset.univ (fun i => w i ^ 2) (Finset.mem_univ k)).symm
    have hQ'_eq : Q' = x ^ 2 + ∑ j ∈ rest, w j ^ 4 := by
      dsimp only [Q', x, rest]
      have h := (Finset.add_sum_erase Finset.univ (fun i => w i ^ 4) (Finset.mem_univ k)).symm
      simpa only [show w k ^ 4 = (w k ^ 2) ^ 2 by ring] using h
    have hb_nn : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiff : t ^ 2 - Q' = 2 * (x * (t - x)) + (b ^ 2 - ∑ j ∈ rest, w j ^ 4) := by
      rw [ht_eq, hQ'_eq]; ring
    -- First term: concavity of `x ↦ x * (t - x)` on `[a0, a1]`:
    have hfirst : min (a0 * (t - a0)) (a1 * (t - a1)) ≤ x * (t - x) := by
      by_cases hlen : a0 = a1
      · have hx_eq : x = a0 := by linarith
        rw [hx_eq]; exact min_le_left _ _
      · have hpos : 0 < a1 - a0 := lt_of_le_of_ne (sub_nonneg.mpr (ha0.trans ha1)) (sub_ne_zero.mpr (Ne.symm hlen)).symm
        have hid : (a1 - a0) * (x * (t - x)) -
            ((a1 - x) * (a0 * (t - a0)) + (x - a0) * (a1 * (t - a1))) =
            (a1 - a0) * (x - a0) * (a1 - x) := by ring
        have hnn : 0 ≤ (a1 - a0) * (x - a0) * (a1 - x) :=
          mul_nonneg (mul_nonneg hpos.le (by linarith)) (by linarith)
        have hm1 : min (a0 * (t - a0)) (a1 * (t - a1)) ≤ a0 * (t - a0) := min_le_left _ _
        have hm2 : min (a0 * (t - a0)) (a1 * (t - a1)) ≤ a1 * (t - a1) := min_le_right _ _
        have hcomb : (a1 - a0) * min (a0 * (t - a0)) (a1 * (t - a1)) ≤
            (a1 - x) * (a0 * (t - a0)) + (x - a0) * (a1 * (t - a1)) := by
          have : (a1 - a0) * min (a0 * (t - a0)) (a1 * (t - a1)) =
              (a1 - x) * min (a0 * (t - a0)) (a1 * (t - a1)) +
              (x - a0) * min (a0 * (t - a0)) (a1 * (t - a1)) := by ring
          rw [this]
          exact add_le_add (mul_le_mul_of_nonneg_left hm1 (by linarith))
            (mul_le_mul_of_nonneg_left hm2 (by linarith))
        exact le_of_mul_le_mul_left (by linarith) hpos
    -- Second term: `∑_{j ≠ k} w_j^4 ≤ min (b^2) (y * b)`!
    have hsum4_le_b2 : ∑ j ∈ rest, w j ^ 4 ≤ b ^ 2 := by
      dsimp only [b]
      have h1 : ∑ j ∈ rest, w j ^ 4 = ∑ j ∈ rest, (w j ^ 2) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => sq_nonneg _)
    have hsum4_le_yb : ∑ j ∈ rest, w j ^ 4 ≤ y * b := by
      dsimp only [b]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      have h1 : w j ^ 4 = w j ^ 2 * w j ^ 2 := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right (hy j hne) (sq_nonneg _)
    have hb_ge : t_lo - a1 ≤ b := by linarith
    have hsec : max 0 (t_lo - a1) * max 0 (t_lo - a1 - y) ≤ b ^ 2 - ∑ j ∈ rest, w j ^ 4 := by
      by_cases h1 : t_lo - a1 ≤ 0
      · rw [max_eq_left h1, zero_mul]; linarith
      · push Not at h1
        by_cases h2 : t_lo - a1 - y ≤ 0
        · rw [max_eq_left h2, mul_zero]; linarith
        · push Not at h2
          rw [max_eq_right h1.le, max_eq_right h2.le]
          have h3 : (t_lo - a1) * (t_lo - a1 - y) ≤ b * (b - y) := by nlinarith
          nlinarith [hsum4_le_yb, h3]
    linarith

/-- Wolkowicz–Styan bound (`a22886` Lemma `lem:tail`):
for `∑ w_i = 1`, `∑ w_i^2 ≤ T`, `0 < l ≤ w k ≤ r ≤ 1`, `a0 ≤ (w k)^2`:
1. `0 ≤ 8 * (T - a0) - (1 - r)^2`, and
2. for every `j ≠ k`, `w j ^ 2 ≤ ((1 - l + √(7 * (8 * (T - a0) - (1 - r)^2))) / 8) ^ 2`. -/
theorem lem_tail_wolkowicz_styan {w : Fin 9 → ℝ} {k : Fin 9} {l r T a0 : ℝ}
    (hsum : ∑ i : Fin 9, w i = 1) (ht : ∑ i : Fin 9, w i ^ 2 ≤ T)
    (hl : l ≤ w k) (hr : w k ≤ r) (hr1 : r ≤ 1) (ha0 : a0 ≤ w k ^ 2) :
    0 ≤ 8 * (T - a0) - (1 - r) ^ 2 ∧
    ∀ j : Fin 9, j ≠ k →
      w j ^ 2 ≤ ((1 - l + Real.sqrt (7 * (8 * (T - a0) - (1 - r) ^ 2))) / 8) ^ 2 := by
  let rest := Finset.univ.erase k
  have hcard : rest.card = 8 := by
    dsimp only [rest]; rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hS : ∑ j ∈ rest, w j = 1 - w k := by
    have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k)
    dsimp only [rest]; linarith
  have hB : ∑ j ∈ rest, w j ^ 2 ≤ T - a0 := by
    have h := Finset.add_sum_erase Finset.univ (fun i => w i ^ 2) (Finset.mem_univ k)
    dsimp only [rest]; linarith
  have hcs8 : (∑ j ∈ rest, w j) ^ 2 ≤ 8 * ∑ j ∈ rest, w j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq rest (fun _ => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h
    exact_mod_cast h
  have hdisc_nn : 0 ≤ 8 * (T - a0) - (1 - r) ^ 2 := by
    have h1 : (1 - r) ^ 2 ≤ (1 - w k) ^ 2 := by nlinarith
    rw [hS] at hcs8; nlinarith
  refine ⟨hdisc_nn, fun j hjk => ?_⟩
  let rest7 := rest.erase j
  have hj_mem : j ∈ rest := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
  have hcard7 : rest7.card = 7 := by
    dsimp only [rest7]; rw [Finset.card_erase_of_mem hj_mem, hcard]
  have hS7 : ∑ i ∈ rest7, w i = (1 - w k) - w j := by
    have h := Finset.add_sum_erase rest w hj_mem
    dsimp only [rest7]; linarith
  have hB7 : ∑ i ∈ rest7, w i ^ 2 = (∑ i ∈ rest, w i ^ 2) - w j ^ 2 := by
    have h := Finset.add_sum_erase rest (fun i => w i ^ 2) hj_mem
    dsimp only [rest7]; linarith
  have hcs7 : (∑ i ∈ rest7, w i) ^ 2 ≤ 7 * ∑ i ∈ rest7, w i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq rest7 (fun _ => (1 : ℝ)) w
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard7] at h
    exact_mod_cast h
  rw [hS7, hB7] at hcs7
  have hsq_8 : (8 * w j - (1 - w k)) ^ 2 ≤ 7 * (8 * (T - a0) - (1 - r) ^ 2) := by
    have h1 : (1 - r) ^ 2 ≤ (1 - w k) ^ 2 := by nlinarith
    nlinarith
  have habs_8 : |8 * w j - (1 - w k)| ≤ Real.sqrt (7 * (8 * (T - a0) - (1 - r) ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_8
  have hbounds := abs_le.mp habs_8
  have hwj_abs : |w j| ≤ (1 - l + Real.sqrt (7 * (8 * (T - a0) - (1 - r) ^ 2))) / 8 := by
    have h1wk_nn : 0 ≤ 1 - w k := by linarith
    have h1wk_le : 1 - w k ≤ 1 - l := by linarith
    rw [abs_le]; constructor <;> linarith
  have h2 := mul_self_le_mul_self (abs_nonneg (w j)) hwj_abs
  simpa only [sq, abs_mul_abs_self] using h2

/-! ### 5. Scalar arithmetic of Lemma `lem:nu` (`N_3 < 0.95`) -/

/-- Exact scalar inequalities of `a22886` Lemma `lem:nu` (`checks/constants.py`):
if `u : Fin 9 → ℝ` is nondecreasing with `∑ u = 1`, `∑ u^2 = t < 1`, and `ν = -(u 0 + u 1 + u 2) ≥ 0.95`,
then `0.934 < t`, `|u i| < 0.57` for every `i : Fin 9`, and
`(10/9) * t^2 - 2*(1-t)^2 - ∑ u^4 > 0.64^2 + 0.36^2`. -/
theorem lem_nu_scalar {u : Fin 9 → ℝ}
    (hsum : ∑ i : Fin 9, u i = 1) (ht1 : ∑ i : Fin 9, u i ^ 2 < 1)
    (hnu : 0.95 ≤ -(u 0 + u 1 + u 2)) :
    let t := ∑ i : Fin 9, u i ^ 2
    0.934 < t ∧
    (∀ i : Fin 9, |u i| < 0.57) ∧
    (0.64 : ℝ) ^ 2 + 0.36 ^ 2 < (10 / 9) * t ^ 2 - 2 * (1 - t) ^ 2 - ∑ i : Fin 9, u i ^ 4 := by
  intro t
  let ν := -(u 0 + u 1 + u 2)
  have hs6 : u 3 + u 4 + u 5 + u 6 + u 7 + u 8 = 1 + ν := by
    dsimp only [ν]; rw [sum_univ_nine] at hsum; linarith
  have hs3 : u 0 + u 1 + u 2 = -ν := by dsimp only [ν]; ring
  have hvar : t - ν ^ 2 / 3 - (1 + ν) ^ 2 / 6 =
      ((u 0 + ν / 3) ^ 2 + (u 1 + ν / 3) ^ 2 + (u 2 + ν / 3) ^ 2) +
      ((u 3 - (1 + ν) / 6) ^ 2 + (u 4 - (1 + ν) / 6) ^ 2 + (u 5 - (1 + ν) / 6) ^ 2 +
       (u 6 - (1 + ν) / 6) ^ 2 + (u 7 - (1 + ν) / 6) ^ 2 + (u 8 - (1 + ν) / 6) ^ 2) := by
    dsimp only [t]; rw [sum_univ_nine]
    linear_combination -(2 * ν / 3) * hs3 + ((1 + ν) / 3) * hs6
  have hvar_nn : 0 ≤ t - ν ^ 2 / 3 - (1 + ν) ^ 2 / 6 := by rw [hvar]; positivity
  have hbase_lo : 0.934 < ν ^ 2 / 3 + (1 + ν) ^ 2 / 6 := by nlinarith
  have ht_lo : 0.934 < t := by linarith
  have hvar_lt : t - ν ^ 2 / 3 - (1 + ν) ^ 2 / 6 < 0.066 := by linarith
  have hnu_ge : (0.95 : ℝ) ≤ ν := hnu
  have hnu_le1 : ν ≤ 1 := by
    by_contra hgt; push Not at hgt; nlinarith only [hvar_nn, ht1, hgt]
  have abs_lt_of_sq_lt : ∀ {x c : ℝ}, 0 ≤ c → x ^ 2 < c ^ 2 → |x| < c := by
    intro x c hc h
    rw [← sq_abs] at h
    exact lt_of_pow_lt_pow_left₀ 2 hc h
  -- Every entry satisfies `|u i| < 0.57`!
  have habs_lt : ∀ i : Fin 9, |u i| < 0.57 := by
    have hdev3 : ∀ a b c : ℝ, a + b + c = -ν →
        (a + ν / 3) ^ 2 + (b + ν / 3) ^ 2 + (c + ν / 3) ^ 2 < 0.066 → |a| < 0.57 := by
      intro a b c hs hd
      have hcs : (b + c + 2 * ν / 3) ^ 2 ≤ 2 * ((b + ν / 3) ^ 2 + (c + ν / 3) ^ 2) := by
        have hid : 2 * ((b + ν / 3) ^ 2 + (c + ν / 3) ^ 2) - (b + c + 2 * ν / 3) ^ 2 = (b - c) ^ 2 := by ring
        have hnn : 0 ≤ (b - c) ^ 2 := sq_nonneg _
        linarith only [hid, hnn]
      have h1 : (a + ν / 3) ^ 2 < 2 / 3 * 0.066 := by
        have : b + c + 2 * ν / 3 = -(a + ν / 3) := by linarith only [hs]
        rw [this, neg_sq] at hcs; linarith only [hcs, hd]
      have h2 : |a + ν / 3| < 0.57 - 1 / 3 := by
        have hsq : (2 / 3 : ℝ) * 0.066 < (0.57 - 1 / 3) ^ 2 := by norm_num
        exact abs_lt_of_sq_lt (by norm_num) (lt_trans h1 hsq)
      rw [abs_lt] at h2 ⊢; constructor <;> linarith only [h2.1, h2.2, hnu_ge, hnu_le1]
    have hdev6 : ∀ a b c d e f : ℝ, a + b + c + d + e + f = 1 + ν →
        (a - (1 + ν) / 6) ^ 2 + (b - (1 + ν) / 6) ^ 2 + (c - (1 + ν) / 6) ^ 2 +
        (d - (1 + ν) / 6) ^ 2 + (e - (1 + ν) / 6) ^ 2 + (f - (1 + ν) / 6) ^ 2 < 0.066 →
        |a| < 0.57 := by
      intro a b c d e f hs hd
      have hcs : ((b - (1 + ν) / 6) + (c - (1 + ν) / 6) + (d - (1 + ν) / 6) +
          (e - (1 + ν) / 6) + (f - (1 + ν) / 6)) ^ 2 ≤
          5 * ((b - (1 + ν) / 6) ^ 2 + (c - (1 + ν) / 6) ^ 2 + (d - (1 + ν) / 6) ^ 2 +
            (e - (1 + ν) / 6) ^ 2 + (f - (1 + ν) / 6) ^ 2) := by
        have hid : 5 * ((b - (1 + ν) / 6) ^ 2 + (c - (1 + ν) / 6) ^ 2 + (d - (1 + ν) / 6) ^ 2 +
            (e - (1 + ν) / 6) ^ 2 + (f - (1 + ν) / 6) ^ 2) -
            ((b - (1 + ν) / 6) + (c - (1 + ν) / 6) + (d - (1 + ν) / 6) +
              (e - (1 + ν) / 6) + (f - (1 + ν) / 6)) ^ 2 =
            (b - c) ^ 2 + (b - d) ^ 2 + (b - e) ^ 2 + (b - f) ^ 2 +
            (c - d) ^ 2 + (c - e) ^ 2 + (c - f) ^ 2 +
            (d - e) ^ 2 + (d - f) ^ 2 + (e - f) ^ 2 := by ring
        have hnn : 0 ≤ (b - c) ^ 2 + (b - d) ^ 2 + (b - e) ^ 2 + (b - f) ^ 2 +
            (c - d) ^ 2 + (c - e) ^ 2 + (c - f) ^ 2 +
            (d - e) ^ 2 + (d - f) ^ 2 + (e - f) ^ 2 := by positivity
        linarith only [hid, hnn]
      have h1 : (a - (1 + ν) / 6) ^ 2 < 5 / 6 * 0.066 := by
        have : (b - (1 + ν) / 6) + (c - (1 + ν) / 6) + (d - (1 + ν) / 6) +
            (e - (1 + ν) / 6) + (f - (1 + ν) / 6) = -(a - (1 + ν) / 6) := by linarith only [hs]
        rw [this, neg_sq] at hcs; linarith only [hcs, hd]
      have h2 : |a - (1 + ν) / 6| < 0.57 - 1 / 3 := by
        have hsq : (5 / 6 : ℝ) * 0.066 < (0.57 - 1 / 3) ^ 2 := by norm_num
        exact abs_lt_of_sq_lt (by norm_num) (lt_trans h1 hsq)
      rw [abs_lt] at h2 ⊢; constructor <;> linarith only [h2.1, h2.2, hnu_ge, hnu_le1]
    have hd3 : (u 0 + ν / 3) ^ 2 + (u 1 + ν / 3) ^ 2 + (u 2 + ν / 3) ^ 2 < 0.066 := by
      have hnn : 0 ≤ (u 3 - (1 + ν) / 6) ^ 2 + (u 4 - (1 + ν) / 6) ^ 2 + (u 5 - (1 + ν) / 6) ^ 2 +
          (u 6 - (1 + ν) / 6) ^ 2 + (u 7 - (1 + ν) / 6) ^ 2 + (u 8 - (1 + ν) / 6) ^ 2 := by positivity
      linarith only [hvar, hvar_lt, hnn]
    have hd6 : (u 3 - (1 + ν) / 6) ^ 2 + (u 4 - (1 + ν) / 6) ^ 2 + (u 5 - (1 + ν) / 6) ^ 2 +
        (u 6 - (1 + ν) / 6) ^ 2 + (u 7 - (1 + ν) / 6) ^ 2 + (u 8 - (1 + ν) / 6) ^ 2 < 0.066 := by
      have hnn : 0 ≤ (u 0 + ν / 3) ^ 2 + (u 1 + ν / 3) ^ 2 + (u 2 + ν / 3) ^ 2 := by positivity
      linarith only [hvar, hvar_lt, hnn]
    intro i; fin_cases i
    · exact hdev3 (u 0) (u 1) (u 2) (by dsimp only [ν]; ring) hd3
    · exact hdev3 (u 1) (u 0) (u 2) (by dsimp only [ν]; ring) (by linarith only [hd3])
    · exact hdev3 (u 2) (u 0) (u 1) (by dsimp only [ν]; ring) (by linarith only [hd3])
    · exact hdev6 (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) hs6 hd6
    · exact hdev6 (u 4) (u 3) (u 5) (u 6) (u 7) (u 8) (by linarith only [hs6]) (by linarith only [hd6])
    · exact hdev6 (u 5) (u 3) (u 4) (u 6) (u 7) (u 8) (by linarith only [hs6]) (by linarith only [hd6])
    · exact hdev6 (u 6) (u 3) (u 4) (u 5) (u 7) (u 8) (by linarith only [hs6]) (by linarith only [hd6])
    · exact hdev6 (u 7) (u 3) (u 4) (u 5) (u 6) (u 8) (by linarith only [hs6]) (by linarith only [hd6])
    · exact hdev6 (u 8) (u 3) (u 4) (u 5) (u 6) (u 7) (by linarith only [hs6]) (by linarith only [hd6])
  refine ⟨ht_lo, habs_lt, ?_⟩
  have hQ_le : ∑ i : Fin 9, u i ^ 4 ≤ 0.57 ^ 2 * t := by
    dsimp only [t]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : u i ^ 4 = u i ^ 2 * u i ^ 2 := by ring
    have h2 : u i ^ 2 ≤ 0.57 ^ 2 := by
      have hab := abs_lt.mp (habs_lt i)
      nlinarith only [hab.1, hab.2]
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have ht_lt1 : t < 1 := ht1
  have hQ_le' : ∑ i : Fin 9, u i ^ 4 ≤ 0.57 ^ 2 := by nlinarith only [hQ_le, ht_lt1]
  nlinarith only [ht_lo, ht_lt1, hQ_le']

/-- Product expectation check in `lem:nu` (`checks/constants.py`):
`0.8 * 0.77 - 0.2 * 0.23 * (421 / 579) > 0.57`. -/
theorem lem_nu_product_const : (0.57 : ℝ) < 0.8 * 0.77 - 0.2 * 0.23 * (421 / 579) := by
  norm_num

#print axioms elementary_B_L_462
#print axioms elementary_A_bounds
#print axioms lem_hull
#print axioms lem_arm_marginal_scalar
#print axioms lem_tail_scalar
#print axioms lem_tail_wolkowicz_styan
#print axioms lem_nu_scalar
end Qutrit.ScalarBounds
