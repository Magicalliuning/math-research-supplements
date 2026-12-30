import EnergyDefect
import GreenDipole

/-!
Local refinement estimates for A402155. From a draft of Liuning Peng
(@Magicalliuning) with Antigravity (Gemini), repaired and verified
with OpenAI Codex (GPT-6). Apache-2.0.
-/
noncomputable section
namespace RotorLog
open Finset Real OMA.S_oeis_a402155
set_option maxHeartbeats 1800000
def refineR (m : ℕ) (f : Pt → ℝ) (p : Pt) : ℝ :=
  let x : ℤ := p.1 / (m : ℤ)
  let i : ℤ := p.1 % (m : ℤ)
  let y : ℤ := p.2 / (m : ℤ)
  let j : ℤ := p.2 % (m : ℤ)
  ((((m : ℤ) - i : ℤ) : ℝ) * (((m : ℤ) - j : ℤ) : ℝ) * f (x, y) +
   ((i : ℤ) : ℝ) * (((m : ℤ) - j : ℤ) : ℝ) * f (x + 1, y) +
   (((m : ℤ) - i : ℤ) : ℝ) * ((j : ℤ) : ℝ) * f (x, y + 1) +
   ((i : ℤ) : ℝ) * ((j : ℤ) : ℝ) * f (x + 1, y + 1)) / (m : ℝ)

lemma refineR_int (m : ℕ) (u : Pt → ℤ) (p : Pt) :
    refineR m (fun q => (u q : ℝ)) p = refine m u p := by
  unfold refineR refine; push_cast; rfl

lemma refineR_sub (m : ℕ) (f g : Pt → ℝ) (p : Pt) :
    refineR m (fun q => f q - g q) p = refineR m f p - refineR m g p := by
  unfold refineR; ring

lemma refineR_smul (m : ℕ) (c : ℝ) (f : Pt → ℝ) (p : Pt) :
    refineR m (fun q => c * f q) p = c * refineR m f p := by
  unfold refineR; ring

lemma refineR_vdiff {m : ℕ} (hm : 1 ≤ m) (f : Pt → ℝ) (X Y : ℤ) :
    refineR m f (X, Y + 1) - refineR m f (X, Y) =
      (((m : ℤ) - X % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) *
        (f (X / (m : ℤ), Y / (m : ℤ) + 1) - f (X / (m : ℤ), Y / (m : ℤ))) +
      ((X % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) *
        (f (X / (m : ℤ) + 1, Y / (m : ℤ) + 1) - f (X / (m : ℤ) + 1, Y / (m : ℤ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  unfold refineR; dsimp only
  set x : ℤ := X / (m : ℤ)
  set i : ℤ := X % (m : ℤ)
  set y : ℤ := Y / (m : ℤ)
  set j : ℤ := Y % (m : ℤ)
  have hj0 : 0 ≤ j := Int.emod_nonneg Y hmZ.ne'
  have hjlt : j < (m : ℤ) := Int.emod_lt_of_pos Y hmZ
  have hY : (m : ℤ) * y + j = Y := Int.mul_ediv_add_emod Y (m : ℤ)
  by_cases hjtop : j + 1 = (m : ℤ)
  · have hdiv1 : (Y + 1) / (m : ℤ) = y + 1 := by
      have : Y + 1 = (m : ℤ) * (y + 1) := by linarith
      rw [this, Int.mul_ediv_cancel_left _ hmZ.ne']
    have hmod1 : (Y + 1) % (m : ℤ) = 0 := by
      have : Y + 1 = (m : ℤ) * (y + 1) := by linarith
      rw [this, Int.mul_emod_right]
    rw [hdiv1, hmod1]
    have hjm : (m : ℤ) - j = 1 := by omega
    have hj_eq : j = (m : ℤ) - 1 := by omega
    rw [hjm, hj_eq]; push_cast; field_simp [hm_pos.ne']; ring
  · have hjlt2 : j + 1 < (m : ℤ) := by omega
    have hdiv1 : (Y + 1) / (m : ℤ) = y := by
      have h1 : Y + 1 = (m : ℤ) * y + (j + 1) := by linarith
      rw [h1, Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) hjlt2, add_zero]
    have hmod1 : (Y + 1) % (m : ℤ) = j + 1 := by
      have h1 : Y + 1 = (m : ℤ) * y + (j + 1) := by linarith
      rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hjlt2]
    rw [hdiv1, hmod1]; push_cast; field_simp [hm_pos.ne']; ring

lemma refineR_hdiff {m : ℕ} (hm : 1 ≤ m) (f : Pt → ℝ) (X Y : ℤ) :
    refineR m f (X, Y) - refineR m f (X + 1, Y) =
      (((m : ℤ) - Y % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) *
        (f (X / (m : ℤ), Y / (m : ℤ)) - f (X / (m : ℤ) + 1, Y / (m : ℤ))) +
      ((Y % (m : ℤ) : ℤ) : ℝ) / (m : ℝ) *
        (f (X / (m : ℤ), Y / (m : ℤ) + 1) - f (X / (m : ℤ) + 1, Y / (m : ℤ) + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  unfold refineR; dsimp only
  set x : ℤ := X / (m : ℤ)
  set i : ℤ := X % (m : ℤ)
  set y : ℤ := Y / (m : ℤ)
  set j : ℤ := Y % (m : ℤ)
  have hi0 : 0 ≤ i := Int.emod_nonneg X hmZ.ne'
  have hilt : i < (m : ℤ) := Int.emod_lt_of_pos X hmZ
  have hX : (m : ℤ) * x + i = X := Int.mul_ediv_add_emod X (m : ℤ)
  by_cases hitop : i + 1 = (m : ℤ)
  · have hdiv1 : (X + 1) / (m : ℤ) = x + 1 := by
      have : X + 1 = (m : ℤ) * (x + 1) := by linarith
      rw [this, Int.mul_ediv_cancel_left _ hmZ.ne']
    have hmod1 : (X + 1) % (m : ℤ) = 0 := by
      have : X + 1 = (m : ℤ) * (x + 1) := by linarith
      rw [this, Int.mul_emod_right]
    rw [hdiv1, hmod1]
    have him : (m : ℤ) - i = 1 := by omega
    have hi_eq : i = (m : ℤ) - 1 := by omega
    rw [him, hi_eq]; push_cast; field_simp [hm_pos.ne']; ring
  · have hilt2 : i + 1 < (m : ℤ) := by omega
    have hdiv1 : (X + 1) / (m : ℤ) = x := by
      have h1 : X + 1 = (m : ℤ) * x + (i + 1) := by linarith
      rw [h1, Int.mul_add_ediv_left _ _ hmZ.ne', Int.ediv_eq_zero_of_lt (by omega) hilt2, add_zero]
    have hmod1 : (X + 1) % (m : ℤ) = i + 1 := by
      have h1 : X + 1 = (m : ℤ) * x + (i + 1) := by linarith
      rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hilt2]
    rw [hdiv1, hmod1]; push_cast; field_simp [hm_pos.ne']; ring

/-- Helper: coarse corner distance lower bound `(3 / 4) * r_c ≤ max |x + dx| (y + dy)`. -/
private lemma corner_rad_ge {x y dx dy : ℤ} (hy : 0 ≤ y) (hrc : 4 ≤ max |x| y)
    (hdx : 0 ≤ dx ∧ dx ≤ 1) (hdy : 0 ≤ dy ∧ dy ≤ 1) :
    (3 / 4 : ℝ) * (max |(x : ℝ)| (y : ℝ)) ≤ max |((x + dx : ℤ) : ℝ)| ((y + dy : ℤ) : ℝ) := by
  have hrcR : (4 : ℝ) ≤ max |(x : ℝ)| (y : ℝ) := by
    have h1 : (4 : ℝ) ≤ ((max |x| y : ℤ) : ℝ) := by exact_mod_cast hrc
    simpa [Int.cast_max, Int.cast_abs] using h1
  rcases le_total |(x : ℝ)| (y : ℝ) with h | h
  · rw [max_eq_right h]
    have hdyR : (0 : ℝ) ≤ (dy : ℝ) := by exact_mod_cast hdy.1
    calc (3 / 4 : ℝ) * (y : ℝ) ≤ (y : ℝ) + (dy : ℝ) := by linarith [show (0 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy]
      _ = ((y + dy : ℤ) : ℝ) := by push_cast; ring
      _ ≤ max |((x + dx : ℤ) : ℝ)| ((y + dy : ℤ) : ℝ) := le_max_right _ _
  · rw [max_eq_left h]
    have hdxR : |(dx : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
    have htri : |(x : ℝ)| - |(dx : ℝ)| ≤ |(x : ℝ) + (dx : ℝ)| := by
      have := abs_add_le ((x : ℝ) + (dx : ℝ)) (-(dx : ℝ))
      simp only [add_neg_cancel_right, abs_neg] at this; linarith
    have hx4 : (4 : ℝ) ≤ |(x : ℝ)| := by rw [max_eq_left h] at hrcR; exact hrcR
    calc (3 / 4 : ℝ) * |(x : ℝ)| ≤ |(x : ℝ) + (dx : ℝ)| := by linarith
      _ = |((x + dx : ℤ) : ℝ)| := by push_cast; rfl
      _ ≤ max |((x + dx : ℤ) : ℝ)| ((y + dy : ℤ) : ℝ) := le_max_left _ _

/-- Helper: fine point distance lower bound `(3 / 4) * m * r_c ≤ max |m*x + i| (m*y + j)`. -/
private lemma fine_rad_ge {m : ℕ} (hm : 1 ≤ m) {x y i j : ℤ} (hy : 0 ≤ y) (hrc : 4 ≤ max |x| y)
    (hi : 0 ≤ i ∧ i ≤ (m : ℤ)) (hj : 0 ≤ j ∧ j ≤ (m : ℤ)) :
    (3 / 4 : ℝ) * (m : ℝ) * (max |(x : ℝ)| (y : ℝ)) ≤
      max |(((m : ℤ) * x + i : ℤ) : ℝ)| (((m : ℤ) * y + j : ℤ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrcR : (4 : ℝ) ≤ max |(x : ℝ)| (y : ℝ) := by
    have h1 : (4 : ℝ) ≤ ((max |x| y : ℤ) : ℝ) := by exact_mod_cast hrc
    simpa [Int.cast_max, Int.cast_abs] using h1
  rcases le_total |(x : ℝ)| (y : ℝ) with h | h
  · rw [max_eq_right h]
    have hjR : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hyR : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    calc (3 / 4 : ℝ) * (m : ℝ) * (y : ℝ) ≤ (m : ℝ) * (y : ℝ) + (j : ℝ) := by nlinarith
      _ = (((m : ℤ) * y + j : ℤ) : ℝ) := by push_cast; ring
      _ ≤ _ := le_max_right _ _
  · rw [max_eq_left h]
    have hiR : |(i : ℝ)| ≤ (m : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hi.1)]; exact_mod_cast hi.2
    have htri : |(m : ℝ) * (x : ℝ)| - |(i : ℝ)| ≤ |(m : ℝ) * (x : ℝ) + (i : ℝ)| := by
      have := abs_add_le ((m : ℝ) * (x : ℝ) + (i : ℝ)) (-(i : ℝ))
      simp only [add_neg_cancel_right, abs_neg] at this; linarith
    rw [abs_mul, abs_of_pos hm_pos] at htri
    have hx4 : (4 : ℝ) ≤ |(x : ℝ)| := by rw [max_eq_left h] at hrcR; exact hrcR
    calc (3 / 4 : ℝ) * (m : ℝ) * |(x : ℝ)| ≤ |(m : ℝ) * (x : ℝ) + (i : ℝ)| := by nlinarith
      _ = |(((m : ℤ) * x + i : ℤ) : ℝ)| := by push_cast; rfl
      _ ≤ _ := le_max_left _ _

/-- Pointwise error of `Ginf` vs `dipoleH` at any corner `(x + dx, y + dy)` (`r_c ≥ 4`). -/
private lemma Ginf_corner_err {x y dx dy : ℤ} (hy : 0 ≤ y) (hrc : 4 ≤ max |x| y)
    (hdx : 0 ≤ dx ∧ dx ≤ 1) (hdy : 0 ≤ dy ∧ dy ≤ 1) :
    |Ginf (x + dx, y + dy) - dipoleH ((x + dx : ℤ) : ℝ) ((y + dy : ℤ) : ℝ)| ≤
      300000 / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
  have h1 := Ginf_dipole_err_nonneg (x := x + dx) (y := y + dy) (by omega)
  have hrad := corner_rad_ge hy hrc hdx hdy
  have hr_pos : 0 < max |(x : ℝ)| (y : ℝ) := by
    have h1' : (4 : ℝ) ≤ ((max |x| y : ℤ) : ℝ) := by exact_mod_cast hrc
    have h2 : (4 : ℝ) ≤ max |(x : ℝ)| (y : ℝ) := by simpa [Int.cast_max, Int.cast_abs] using h1'
    linarith
  have hpow : ((3 / 4 : ℝ) * max |(x : ℝ)| (y : ℝ)) ^ 3 ≤
      (max |((x + dx : ℤ) : ℝ)| ((y + dy : ℤ) : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hrad 3
  calc _ ≤ 100000 / (max |((x + dx : ℤ) : ℝ)| ((y + dy : ℤ) : ℝ)) ^ 3 := h1
    _ ≤ 100000 / ((3 / 4 : ℝ) * max |(x : ℝ)| (y : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    _ = (6400000 / 27) / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by ring
    _ ≤ 300000 / (max |(x : ℝ)| (y : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Pointwise error of `m² * Ginf (m*x+i, m*y+j)` vs `m * dipoleH (x+i/m, y+j/m)` (`r_c ≥ 4`). -/
private lemma Ginf_fine_err {m : ℕ} (hm : 1 ≤ m) {x y i j : ℤ} (hy : 0 ≤ y) (hrc : 4 ≤ max |x| y)
    (hi : 0 ≤ i ∧ i ≤ (m : ℤ)) (hj : 0 ≤ j ∧ j ≤ (m : ℤ)) :
    |(m : ℝ) ^ 2 * Ginf ((m : ℤ) * x + i, (m : ℤ) * y + j) -
      (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))| ≤
      300000 / ((m : ℝ) * (max |(x : ℝ)| (y : ℝ)) ^ 3) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_pos : 0 < max |(x : ℝ)| (y : ℝ) := by
    have h1' : (4 : ℝ) ≤ ((max |x| y : ℤ) : ℝ) := by exact_mod_cast hrc
    have h2 : (4 : ℝ) ≤ max |(x : ℝ)| (y : ℝ) := by simpa [Int.cast_max, Int.cast_abs] using h1'
    linarith
  have hhom : (m : ℝ) ^ 2 * dipoleH (((m : ℤ) * x + i : ℤ) : ℝ) (((m : ℤ) * y + j : ℤ) : ℝ) =
      (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)) := by
    have h1 : (((m : ℤ) * x + i : ℤ) : ℝ) = (m : ℝ) * ((x : ℝ) + (i : ℝ) / (m : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']
    have h2 : (((m : ℤ) * y + j : ℤ) : ℝ) = (m : ℝ) * ((y : ℝ) + (j : ℝ) / (m : ℝ)) := by
      push_cast; field_simp [hm_pos.ne']
    rw [h1, h2, sq, mul_assoc, dipoleH_homog hm_pos]
  rw [← hhom, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (m : ℝ) ^ 2)]
  have herr := Ginf_dipole_err_nonneg (x := (m : ℤ) * x + i) (y := (m : ℤ) * y + j) (by nlinarith)
  have hrad := fine_rad_ge hm hy hrc hi hj
  have hpow : ((3 / 4 : ℝ) * (m : ℝ) * max |(x : ℝ)| (y : ℝ)) ^ 3 ≤
      (max |(((m : ℤ) * x + i : ℤ) : ℝ)| (((m : ℤ) * y + j : ℤ) : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hrad 3
  calc (m : ℝ) ^ 2 * _ ≤ (m : ℝ) ^ 2 * (100000 / ((3 / 4 : ℝ) * (m : ℝ) * max |(x : ℝ)| (y : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left
          (herr.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)) (by positivity)
    _ = (6400000 / 27) / ((m : ℝ) * (max |(x : ℝ)| (y : ℝ)) ^ 3) := by
        field_simp [hm_pos.ne', hr_pos.ne']; ring
    _ ≤ 300000 / ((m : ℝ) * (max |(x : ℝ)| (y : ℝ)) ^ 3) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Pointwise value bound `|m² Ginf(p) - refineR m Ginf p| ≤ 1000000 * m / r_c³` for `r_c ≥ 4`. -/
lemma Ginf_refine_val_err {m : ℕ} (hm : 1 ≤ m) {X Y : ℤ} (hY : 0 ≤ Y)
    (hrc : 4 ≤ max |(X / (m : ℤ))| (Y / (m : ℤ))) :
    |(m : ℝ) ^ 2 * Ginf (X, Y) - refineR m Ginf (X, Y)| ≤
      1000000 * (m : ℝ) / (max |((X / (m : ℤ) : ℤ) : ℝ)| ((Y / (m : ℤ) : ℤ) : ℝ)) ^ 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  set x : ℤ := X / (m : ℤ)
  set i : ℤ := X % (m : ℤ)
  set y : ℤ := Y / (m : ℤ)
  set j : ℤ := Y % (m : ℤ)
  have hi0 : 0 ≤ i := Int.emod_nonneg X hmZ.ne'
  have hilt : i < (m : ℤ) := Int.emod_lt_of_pos X hmZ
  have hj0 : 0 ≤ j := Int.emod_nonneg Y hmZ.ne'
  have hjlt : j < (m : ℤ) := Int.emod_lt_of_pos Y hmZ
  have hy0 : 0 ≤ y := Int.ediv_nonneg hY hmZ.le
  have hXeq : (m : ℤ) * x + i = X := Int.mul_ediv_add_emod X (m : ℤ)
  have hYeq : (m : ℤ) * y + j = Y := Int.mul_ediv_add_emod Y (m : ℤ)
  set r : ℝ := max |(x : ℝ)| (y : ℝ)
  have hr4 : (4 : ℝ) ≤ r := by
    have h1 : (4 : ℝ) ≤ ((max |x| y : ℤ) : ℝ) := by exact_mod_cast hrc
    simpa [r, Int.cast_max, Int.cast_abs] using h1
  have hr_pos : 0 < r := by linarith
  set u : ℝ := (i : ℝ) / (m : ℝ)
  set v : ℝ := (j : ℝ) / (m : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; exact div_nonneg (by exact_mod_cast hi0) hm_pos.le
  have hu1 : u ≤ 1 := by dsimp [u]; rw [div_le_one hm_pos]; exact_mod_cast hilt.le
  have hv0 : 0 ≤ v := by dsimp [v]; exact div_nonneg (by exact_mod_cast hj0) hm_pos.le
  have hv1 : v ≤ 1 := by dsimp [v]; rw [div_le_one hm_pos]; exact_mod_cast hjlt.le
  -- Linear Taylor approximation `L a b`
  let L : ℝ → ℝ → ℝ := fun a b =>
    dipoleH (x : ℝ) (y : ℝ) +
    a * (-2 * (x : ℝ) * (y : ℝ) / (Real.pi * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ 2)) +
    b * (((x : ℝ) ^ 2 - (y : ℝ) ^ 2) / (Real.pi * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ 2))
  have hL_bilin : (1 - u) * (1 - v) * L 0 0 + u * (1 - v) * L 1 0 +
      (1 - u) * v * L 0 1 + u * v * L 1 1 = L u v := by
    dsimp only [L]; ring
  have hfine := Ginf_fine_err hm hy0 hrc ⟨hi0, hilt.le⟩ ⟨hj0, hjlt.le⟩
  rw [hXeq, hYeq] at hfine
  have hfine' : |(m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + u) ((y : ℝ) + v)| ≤
      300000 * (m : ℝ) / r ^ 3 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : 300000 / ((m : ℝ) * r ^ 3) ≤ 300000 * (m : ℝ) / r ^ 3 := by
      have : 300000 / ((m : ℝ) * r ^ 3) = (300000 / (m : ℝ)) / r ^ 3 := by ring
      rw [this]; apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ hm_pos]; nlinarith
    exact hfine.trans h1
  have htay_uv : |dipoleH ((x : ℝ) + u) ((y : ℝ) + v) - L u v| ≤ 100 / r ^ 3 :=
    dipoleH_taylor_err (by exact_mod_cast hy0) hr4 hu0 hu1 hv0 hv1
  have hcor : ∀ (dx dy : ℤ), (0 ≤ dx ∧ dx ≤ 1) → (0 ≤ dy ∧ dy ≤ 1) →
      |Ginf (x + dx, y + dy) - L (dx : ℝ) (dy : ℝ)| ≤ 300100 / r ^ 3 := by
    intro dx dy hdx hdy
    have h1 := Ginf_corner_err hy0 hrc hdx hdy
    have h2 := dipoleH_taylor_err (x := (x : ℝ)) (y := (y : ℝ)) (u := (dx : ℝ)) (v := (dy : ℝ))
      (by exact_mod_cast hy0) hr4 (by exact_mod_cast hdx.1) (by exact_mod_cast hdx.2)
      (by exact_mod_cast hdy.1) (by exact_mod_cast hdy.2)
    have hcast : dipoleH ((x + dx : ℤ) : ℝ) ((y + dy : ℤ) : ℝ) = dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + (dy : ℝ)) := by
      push_cast; rfl
    rw [hcast] at h1
    have htri := abs_add_le (Ginf (x + dx, y + dy) - dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + (dy : ℝ)))
      (dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + (dy : ℝ)) - L (dx : ℝ) (dy : ℝ))
    have heq : Ginf (x + dx, y + dy) - L (dx : ℝ) (dy : ℝ) =
        (Ginf (x + dx, y + dy) - dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + (dy : ℝ))) +
        (dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + (dy : ℝ)) - L (dx : ℝ) (dy : ℝ)) := by ring
    rw [heq]
    refine htri.trans ((add_le_add h1 h2).trans ?_)
    unfold r
    rw [← add_div]
    norm_num
  have href_eq : refineR m Ginf (X, Y) = (m : ℝ) *
      ((1 - u) * (1 - v) * Ginf (x, y) + u * (1 - v) * Ginf (x + 1, y) +
       (1 - u) * v * Ginf (x, y + 1) + u * v * Ginf (x + 1, y + 1)) := by
    unfold refineR; dsimp only [x, i, y, j, u, v]; push_cast; field_simp [hm_pos.ne']
  have href_L : |refineR m Ginf (X, Y) - (m : ℝ) * L u v| ≤ 300100 * (m : ℝ) / r ^ 3 := by
    rw [href_eq, ← hL_bilin, ← mul_sub, abs_mul, abs_of_pos hm_pos]
    have hc00 := hcor 0 0 ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
    have hc10 := hcor 1 0 ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩
    have hc01 := hcor 0 1 ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩
    have hc11 := hcor 1 1 ⟨by omega, le_rfl⟩ ⟨by omega, le_rfl⟩
    simp only [add_zero, Int.cast_zero, Int.cast_one] at hc00 hc10 hc01 hc11
    have hsplit : ((1 - u) * (1 - v) * Ginf (x, y) + u * (1 - v) * Ginf (x + 1, y) +
        (1 - u) * v * Ginf (x, y + 1) + u * v * Ginf (x + 1, y + 1)) -
        ((1 - u) * (1 - v) * L 0 0 + u * (1 - v) * L 1 0 + (1 - u) * v * L 0 1 + u * v * L 1 1) =
        ((1 - u) * (1 - v) * (Ginf (x, y) - L 0 0) + u * (1 - v) * (Ginf (x + 1, y) - L 1 0)) +
        ((1 - u) * v * (Ginf (x, y + 1) - L 0 1) + u * v * (Ginf (x + 1, y + 1) - L 1 1)) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((1 - u) * (1 - v) * (Ginf (x, y) - L 0 0) + u * (1 - v) * (Ginf (x + 1, y) - L 1 0))
      ((1 - u) * v * (Ginf (x, y + 1) - L 0 1) + u * v * (Ginf (x + 1, y + 1) - L 1 1))
    have htri2 := abs_add_le ((1 - u) * (1 - v) * (Ginf (x, y) - L 0 0)) (u * (1 - v) * (Ginf (x + 1, y) - L 1 0))
    have htri3 := abs_add_le ((1 - u) * v * (Ginf (x, y + 1) - L 0 1)) (u * v * (Ginf (x + 1, y + 1) - L 1 1))
    have w00 : 0 ≤ (1 - u) * (1 - v) := by nlinarith
    have w10 : 0 ≤ u * (1 - v) := by nlinarith
    have w01 : 0 ≤ (1 - u) * v := by nlinarith
    have w11 : 0 ≤ u * v := by nlinarith
    have t00 : |(1 - u) * (1 - v) * (Ginf (x, y) - L 0 0)| ≤ (1 - u) * (1 - v) * (300100 / r ^ 3) := by
      rw [abs_mul, abs_of_nonneg w00]; exact mul_le_mul_of_nonneg_left hc00 w00
    have t10 : |u * (1 - v) * (Ginf (x + 1, y) - L 1 0)| ≤ u * (1 - v) * (300100 / r ^ 3) := by
      rw [abs_mul, abs_of_nonneg w10]; exact mul_le_mul_of_nonneg_left hc10 w10
    have t01 : |(1 - u) * v * (Ginf (x, y + 1) - L 0 1)| ≤ (1 - u) * v * (300100 / r ^ 3) := by
      rw [abs_mul, abs_of_nonneg w01]; exact mul_le_mul_of_nonneg_left hc01 w01
    have t11 : |u * v * (Ginf (x + 1, y + 1) - L 1 1)| ≤ u * v * (300100 / r ^ 3) := by
      rw [abs_mul, abs_of_nonneg w11]; exact mul_le_mul_of_nonneg_left hc11 w11
    have hwsum : (1 - u) * (1 - v) * (300100 / r ^ 3) + u * (1 - v) * (300100 / r ^ 3) +
        (1 - u) * v * (300100 / r ^ 3) + u * v * (300100 / r ^ 3) = 300100 / r ^ 3 := by ring
    have hbd : |((1 - u) * (1 - v) * (Ginf (x, y) - L 0 0) + u * (1 - v) * (Ginf (x + 1, y) - L 1 0)) +
        ((1 - u) * v * (Ginf (x, y + 1) - L 0 1) + u * v * (Ginf (x + 1, y + 1) - L 1 1))| ≤ 300100 / r ^ 3 := by
      linarith
    calc (m : ℝ) * _ ≤ (m : ℝ) * (300100 / r ^ 3) := mul_le_mul_of_nonneg_left hbd hm_pos.le
      _ = 300100 * (m : ℝ) / r ^ 3 := by ring
  -- Combine all three via triangle inequality
  have hfinal_tri : |(m : ℝ) ^ 2 * Ginf (X, Y) - refineR m Ginf (X, Y)| ≤
      |(m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + u) ((y : ℝ) + v)| +
      (m : ℝ) * |dipoleH ((x : ℝ) + u) ((y : ℝ) + v) - L u v| +
      |refineR m Ginf (X, Y) - (m : ℝ) * L u v| := by
    have heq : (m : ℝ) ^ 2 * Ginf (X, Y) - refineR m Ginf (X, Y) =
        ((m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + u) ((y : ℝ) + v)) +
        ((m : ℝ) * (dipoleH ((x : ℝ) + u) ((y : ℝ) + v) - L u v) -
         (refineR m Ginf (X, Y) - (m : ℝ) * L u v)) := by ring
    rw [heq]
    have h1 := abs_add_le ((m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + u) ((y : ℝ) + v))
      ((m : ℝ) * (dipoleH ((x : ℝ) + u) ((y : ℝ) + v) - L u v) - (refineR m Ginf (X, Y) - (m : ℝ) * L u v))
    have h2 := abs_sub ((m : ℝ) * (dipoleH ((x : ℝ) + u) ((y : ℝ) + v) - L u v)) (refineR m Ginf (X, Y) - (m : ℝ) * L u v)
    rw [abs_mul, abs_of_pos hm_pos] at h2
    linarith
  have hm_tay : (m : ℝ) * |dipoleH ((x : ℝ) + u) ((y : ℝ) + v) - L u v| ≤ 100 * (m : ℝ) / r ^ 3 := by
    calc _ ≤ (m : ℝ) * (100 / r ^ 3) := mul_le_mul_of_nonneg_left htay_uv hm_pos.le
      _ = 100 * (m : ℝ) / r ^ 3 := by ring
  have hsum : 300000 * (m : ℝ) / r ^ 3 + 100 * (m : ℝ) / r ^ 3 + 300100 * (m : ℝ) / r ^ 3 ≤
      1000000 * (m : ℝ) / r ^ 3 := by
    have : 300000 * (m : ℝ) / r ^ 3 + 100 * (m : ℝ) / r ^ 3 + 300100 * (m : ℝ) / r ^ 3 =
        600200 * (m : ℝ) / r ^ 3 := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Coarse vertical second-difference bound and fine-edge vertical refinement error bound for `Ginf`. -/
lemma Ginf_vgrad_bounds {m : ℕ} (hm : 1 ≤ m) {X Y : ℤ} (hY : 0 ≤ Y)
    (hrc : 4 ≤ max |(X / (m : ℤ))| (Y / (m : ℤ))) :
    let x := X / (m : ℤ)
    let y := Y / (m : ℤ)
    let r := max |(x : ℝ)| (y : ℝ)
    |(Ginf (x + 1, y + 1) - Ginf (x + 1, y)) - (Ginf (x, y + 1) - Ginf (x, y))| ≤ 2000000 / r ^ 3 ∧
    |(m : ℝ) ^ 2 * (Ginf (X, Y + 1) - Ginf (X, Y)) -
      (refineR m Ginf (X, Y + 1) - refineR m Ginf (X, Y))| ≤ 2000000 / r ^ 3 := by
  intro x y r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  set i : ℤ := X % (m : ℤ)
  set j : ℤ := Y % (m : ℤ)
  have hi0 : 0 ≤ i := Int.emod_nonneg X hmZ.ne'
  have hilt : i < (m : ℤ) := Int.emod_lt_of_pos X hmZ
  have hj0 : 0 ≤ j := Int.emod_nonneg Y hmZ.ne'
  have hjlt : j < (m : ℤ) := Int.emod_lt_of_pos Y hmZ
  have hy0 : 0 ≤ y := Int.ediv_nonneg hY hmZ.le
  have hXeq : (m : ℤ) * x + i = X := Int.mul_ediv_add_emod X (m : ℤ)
  have hYeq : (m : ℤ) * y + j = Y := Int.mul_ediv_add_emod Y (m : ℤ)
  have hr4 : (4 : ℝ) ≤ r := by
    have h1 : (4 : ℝ) ≤ ((max |x| y : ℤ) : ℝ) := by exact_mod_cast hrc
    simpa [r, Int.cast_max, Int.cast_abs] using h1
  have hr_pos : 0 < r := by linarith
  set dyH : ℝ := ((x : ℝ) ^ 2 - (y : ℝ) ^ 2) / (Real.pi * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ 2)
  have hcoarse : ∀ dx : ℤ, (0 ≤ dx ∧ dx ≤ 1) →
      |(Ginf (x + dx, y + 1) - Ginf (x + dx, y)) - dyH| ≤ 601000 / r ^ 3 := by
    intro dx hdx
    have hc1 := Ginf_corner_err hy0 hrc hdx ⟨by omega, le_rfl⟩
    have hc0 := Ginf_corner_err hy0 hrc hdx ⟨le_rfl, by omega⟩
    have hvd := dipoleH_vdiff_err (x := (x : ℝ)) (y := (y : ℝ)) (u := (dx : ℝ)) (v := 0) (h := 1)
      (by exact_mod_cast hy0) hr4 (by exact_mod_cast hdx.1) (by exact_mod_cast hdx.2) le_rfl zero_le_one zero_lt_one le_rfl
    simp only [add_zero, div_one] at hvd
    have hcast1 : dipoleH ((x + dx : ℤ) : ℝ) ((y + 1 : ℤ) : ℝ) = dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + 1) := by push_cast; rfl
    have hcast0 : dipoleH ((x + dx : ℤ) : ℝ) ((y + 0 : ℤ) : ℝ) = dipoleH ((x : ℝ) + (dx : ℝ)) (y : ℝ) := by push_cast; simp
    rw [hcast1] at hc1; rw [hcast0] at hc0; simp only [add_zero] at hc0
    have heq : (Ginf (x + dx, y + 1) - Ginf (x + dx, y)) - dyH =
        ((Ginf (x + dx, y + 1) - dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + 1)) -
         (Ginf (x + dx, y) - dipoleH ((x : ℝ) + (dx : ℝ)) (y : ℝ))) +
        ((dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + 1) - dipoleH ((x : ℝ) + (dx : ℝ)) (y : ℝ)) - dyH) := by ring
    rw [heq]
    have h1 := abs_add_le
      ((Ginf (x + dx, y + 1) - dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + 1)) -
       (Ginf (x + dx, y) - dipoleH ((x : ℝ) + (dx : ℝ)) (y : ℝ)))
      ((dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + 1) - dipoleH ((x : ℝ) + (dx : ℝ)) (y : ℝ)) - dyH)
    have h2 := abs_sub (Ginf (x + dx, y + 1) - dipoleH ((x : ℝ) + (dx : ℝ)) ((y : ℝ) + 1))
      (Ginf (x + dx, y) - dipoleH ((x : ℝ) + (dx : ℝ)) (y : ℝ))
    have hsum : 300000 / r ^ 3 + 300000 / r ^ 3 + 1000 / r ^ 3 = 601000 / r ^ 3 := by ring
    linarith
  have hc0 := hcoarse 0 ⟨le_rfl, by omega⟩
  have hc1 := hcoarse 1 ⟨by omega, le_rfl⟩
  simp only [add_zero] at hc0
  constructor
  · have heq : (Ginf (x + 1, y + 1) - Ginf (x + 1, y)) - (Ginf (x, y + 1) - Ginf (x, y)) =
        ((Ginf (x + 1, y + 1) - Ginf (x + 1, y)) - dyH) - ((Ginf (x, y + 1) - Ginf (x, y)) - dyH) := by ring
    rw [heq]
    have h1 := abs_sub ((Ginf (x + 1, y + 1) - Ginf (x + 1, y)) - dyH) ((Ginf (x, y + 1) - Ginf (x, y)) - dyH)
    have h2 : 601000 / r ^ 3 + 601000 / r ^ 3 ≤ 2000000 / r ^ 3 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · -- Fine vertical gradient vs `dyH`
    have hf1 := Ginf_fine_err hm hy0 hrc ⟨hi0, hilt.le⟩ ⟨by omega, by omega⟩ (j := j + 1)
    have hf0 := Ginf_fine_err hm hy0 hrc ⟨hi0, hilt.le⟩ ⟨hj0, hjlt.le⟩
    rw [hXeq, show (m : ℤ) * y + (j + 1) = Y + 1 by omega] at hf1
    rw [hXeq, hYeq] at hf0
    set u : ℝ := (i : ℝ) / (m : ℝ)
    set v : ℝ := (j : ℝ) / (m : ℝ)
    set h : ℝ := 1 / (m : ℝ)
    have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast hi0) hm_pos.le
    have hu1 : u ≤ 1 := by dsimp [u]; rw [div_le_one hm_pos]; exact_mod_cast hilt.le
    have hv0 : 0 ≤ v := div_nonneg (by exact_mod_cast hj0) hm_pos.le
    have hv1 : v ≤ 1 := by dsimp [v]; rw [div_le_one hm_pos]; exact_mod_cast hjlt.le
    have hh0 : 0 < h := by positivity
    have hh1 : h ≤ 1 := by dsimp [h]; rw [div_le_one hm_pos]; exact_mod_cast hm
    have hvd := dipoleH_vdiff_err (by exact_mod_cast hy0) hr4 hu0 hu1 hv0 hv1 hh0 hh1
    have hvd_eq : (dipoleH ((x : ℝ) + u) ((y : ℝ) + v + h) - dipoleH ((x : ℝ) + u) ((y : ℝ) + v)) / h =
        (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + ((j + 1 : ℤ) : ℝ) / (m : ℝ)) -
        (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)) := by
      have hj1 : (y : ℝ) + v + h = (y : ℝ) + ((j + 1 : ℤ) : ℝ) / (m : ℝ) := by
        dsimp [v, h]; push_cast; field_simp [hm_pos.ne']; ring
      rw [hj1]; dsimp [u, v, h]; field_simp [hm_pos.ne']
    rw [hvd_eq] at hvd
    have hfine_dyH : |(m : ℝ) ^ 2 * (Ginf (X, Y + 1) - Ginf (X, Y)) - dyH| ≤ 601000 / r ^ 3 := by
      have h1 : 300000 / ((m : ℝ) * r ^ 3) ≤ 300000 / r ^ 3 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : r ^ 3 ≤ (m : ℝ) * r ^ 3 := by nlinarith [pow_pos hr_pos 3]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
      have heq : (m : ℝ) ^ 2 * (Ginf (X, Y + 1) - Ginf (X, Y)) - dyH =
          (((m : ℝ) ^ 2 * Ginf (X, Y + 1) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + ((j + 1 : ℤ) : ℝ) / (m : ℝ))) -
           ((m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)))) +
          (((m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + ((j + 1 : ℤ) : ℝ) / (m : ℝ)) -
            (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))) - dyH) := by ring
      rw [heq]
      have ha1 := abs_add_le
        (((m : ℝ) ^ 2 * Ginf (X, Y + 1) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + ((j + 1 : ℤ) : ℝ) / (m : ℝ))) -
         ((m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))))
        (((m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + ((j + 1 : ℤ) : ℝ) / (m : ℝ)) -
          (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))) - dyH)
      have ha2 := abs_sub
        ((m : ℝ) ^ 2 * Ginf (X, Y + 1) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + ((j + 1 : ℤ) : ℝ) / (m : ℝ)))
        ((m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)))
      have hsum : 300000 / r ^ 3 + 300000 / r ^ 3 + 1000 / r ^ 3 = 601000 / r ^ 3 := by ring
      linarith
    have href_dyH : |(refineR m Ginf (X, Y + 1) - refineR m Ginf (X, Y)) - dyH| ≤ 601000 / r ^ 3 := by
      rw [refineR_vdiff hm Ginf X Y]
      have hw : (((m : ℤ) - i : ℤ) : ℝ) / (m : ℝ) + ((i : ℤ) : ℝ) / (m : ℝ) = 1 := by
        push_cast; field_simp [hm_pos.ne']; ring
      have hw1 : 0 ≤ (((m : ℤ) - i : ℤ) : ℝ) / (m : ℝ) :=
        div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (m : ℤ) - i)) hm_pos.le
      have hw2 : 0 ≤ ((i : ℤ) : ℝ) / (m : ℝ) := div_nonneg (by exact_mod_cast hi0) hm_pos.le
      have heq : ((((m : ℤ) - i : ℤ) : ℝ) / (m : ℝ) * (Ginf (x, y + 1) - Ginf (x, y)) +
          ((i : ℤ) : ℝ) / (m : ℝ) * (Ginf (x + 1, y + 1) - Ginf (x + 1, y))) - dyH =
          (((m : ℤ) - i : ℤ) : ℝ) / (m : ℝ) * ((Ginf (x, y + 1) - Ginf (x, y)) - dyH) +
          ((i : ℤ) : ℝ) / (m : ℝ) * ((Ginf (x + 1, y + 1) - Ginf (x + 1, y)) - dyH) := by
        linear_combination dyH * hw
      change |((((m : ℤ) - i : ℤ) : ℝ) / (m : ℝ) * (Ginf (x, y + 1) - Ginf (x, y)) +
          ((i : ℤ) : ℝ) / (m : ℝ) * (Ginf (x + 1, y + 1) - Ginf (x + 1, y))) - dyH| ≤ _
      rw [heq]
      have htri := abs_add_le
        ((((m : ℤ) - i : ℤ) : ℝ) / (m : ℝ) * ((Ginf (x, y + 1) - Ginf (x, y)) - dyH))
        (((i : ℤ) : ℝ) / (m : ℝ) * ((Ginf (x + 1, y + 1) - Ginf (x + 1, y)) - dyH))
      rw [abs_mul, abs_of_nonneg hw1, abs_mul, abs_of_nonneg hw2] at htri
      have t1 := mul_le_mul_of_nonneg_left hc0 hw1
      have t2 := mul_le_mul_of_nonneg_left hc1 hw2
      have hcomb : (((m : ℤ) - i : ℤ) : ℝ) / (m : ℝ) * (601000 / r ^ 3) +
          ((i : ℤ) : ℝ) / (m : ℝ) * (601000 / r ^ 3) = 601000 / r ^ 3 := by
        rw [← add_mul, hw, one_mul]
      linarith
    have heq : (m : ℝ) ^ 2 * (Ginf (X, Y + 1) - Ginf (X, Y)) -
        (refineR m Ginf (X, Y + 1) - refineR m Ginf (X, Y)) =
        ((m : ℝ) ^ 2 * (Ginf (X, Y + 1) - Ginf (X, Y)) - dyH) -
        ((refineR m Ginf (X, Y + 1) - refineR m Ginf (X, Y)) - dyH) := by ring
    rw [heq]
    have h1 := abs_sub ((m : ℝ) ^ 2 * (Ginf (X, Y + 1) - Ginf (X, Y)) - dyH)
      ((refineR m Ginf (X, Y + 1) - refineR m Ginf (X, Y)) - dyH)
    have h2 : 601000 / r ^ 3 + 601000 / r ^ 3 ≤ 2000000 / r ^ 3 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

/-- Coarse horizontal second-difference bound and fine-edge horizontal refinement error bound for `Ginf`. -/
lemma Ginf_hgrad_bounds {m : ℕ} (hm : 1 ≤ m) {X Y : ℤ} (hY : 0 ≤ Y)
    (hrc : 4 ≤ max |(X / (m : ℤ))| (Y / (m : ℤ))) :
    let x := X / (m : ℤ)
    let y := Y / (m : ℤ)
    let r := max |(x : ℝ)| (y : ℝ)
    |(Ginf (x, y + 1) - Ginf (x + 1, y + 1)) - (Ginf (x, y) - Ginf (x + 1, y))| ≤ 2000000 / r ^ 3 ∧
    |(m : ℝ) ^ 2 * (Ginf (X, Y) - Ginf (X + 1, Y)) -
      (refineR m Ginf (X, Y) - refineR m Ginf (X + 1, Y))| ≤ 2000000 / r ^ 3 := by
  intro x y r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  set i : ℤ := X % (m : ℤ)
  set j : ℤ := Y % (m : ℤ)
  have hi0 : 0 ≤ i := Int.emod_nonneg X hmZ.ne'
  have hilt : i < (m : ℤ) := Int.emod_lt_of_pos X hmZ
  have hj0 : 0 ≤ j := Int.emod_nonneg Y hmZ.ne'
  have hjlt : j < (m : ℤ) := Int.emod_lt_of_pos Y hmZ
  have hy0 : 0 ≤ y := Int.ediv_nonneg hY hmZ.le
  have hXeq : (m : ℤ) * x + i = X := Int.mul_ediv_add_emod X (m : ℤ)
  have hYeq : (m : ℤ) * y + j = Y := Int.mul_ediv_add_emod Y (m : ℤ)
  have hr4 : (4 : ℝ) ≤ r := by
    have h1 : (4 : ℝ) ≤ ((max |x| y : ℤ) : ℝ) := by exact_mod_cast hrc
    simpa [r, Int.cast_max, Int.cast_abs] using h1
  have hr_pos : 0 < r := by linarith
  set dxH : ℝ := (2 * (x : ℝ) * (y : ℝ)) / (Real.pi * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ 2)
  have hcoarse : ∀ dy : ℤ, (0 ≤ dy ∧ dy ≤ 1) →
      |(Ginf (x, y + dy) - Ginf (x + 1, y + dy)) - dxH| ≤ 601000 / r ^ 3 := by
    intro dy hdy
    have hc0 := Ginf_corner_err hy0 hrc ⟨le_rfl, by omega⟩ hdy
    have hc1 := Ginf_corner_err hy0 hrc ⟨by omega, le_rfl⟩ hdy
    have hhd := dipoleH_hdiff_err (x := (x : ℝ)) (y := (y : ℝ)) (u := 0) (v := (dy : ℝ)) (h := 1)
      (by exact_mod_cast hy0) hr4 le_rfl zero_le_one (by exact_mod_cast hdy.1) (by exact_mod_cast hdy.2) zero_lt_one le_rfl
    simp only [add_zero, div_one] at hhd
    have hcast0 : dipoleH ((x + 0 : ℤ) : ℝ) ((y + dy : ℤ) : ℝ) = dipoleH (x : ℝ) ((y : ℝ) + (dy : ℝ)) := by push_cast; simp
    have hcast1 : dipoleH ((x + 1 : ℤ) : ℝ) ((y + dy : ℤ) : ℝ) = dipoleH ((x : ℝ) + 1) ((y : ℝ) + (dy : ℝ)) := by push_cast; rfl
    rw [hcast0] at hc0; rw [hcast1] at hc1; simp only [add_zero] at hc0
    have heq : (Ginf (x, y + dy) - Ginf (x + 1, y + dy)) - dxH =
        ((Ginf (x, y + dy) - dipoleH (x : ℝ) ((y : ℝ) + (dy : ℝ))) -
         (Ginf (x + 1, y + dy) - dipoleH ((x : ℝ) + 1) ((y : ℝ) + (dy : ℝ)))) +
        ((dipoleH (x : ℝ) ((y : ℝ) + (dy : ℝ)) - dipoleH ((x : ℝ) + 1) ((y : ℝ) + (dy : ℝ))) - dxH) := by ring
    rw [heq]
    have h1 := abs_add_le
      ((Ginf (x, y + dy) - dipoleH (x : ℝ) ((y : ℝ) + (dy : ℝ))) -
       (Ginf (x + 1, y + dy) - dipoleH ((x : ℝ) + 1) ((y : ℝ) + (dy : ℝ))))
      ((dipoleH (x : ℝ) ((y : ℝ) + (dy : ℝ)) - dipoleH ((x : ℝ) + 1) ((y : ℝ) + (dy : ℝ))) - dxH)
    have h2 := abs_sub (Ginf (x, y + dy) - dipoleH (x : ℝ) ((y : ℝ) + (dy : ℝ)))
      (Ginf (x + 1, y + dy) - dipoleH ((x : ℝ) + 1) ((y : ℝ) + (dy : ℝ)))
    have hsum : 300000 / r ^ 3 + 300000 / r ^ 3 + 1000 / r ^ 3 = 601000 / r ^ 3 := by ring
    linarith
  have hc0 := hcoarse 0 ⟨le_rfl, by omega⟩
  have hc1 := hcoarse 1 ⟨by omega, le_rfl⟩
  simp only [add_zero] at hc0
  constructor
  · have heq : (Ginf (x, y + 1) - Ginf (x + 1, y + 1)) - (Ginf (x, y) - Ginf (x + 1, y)) =
        ((Ginf (x, y + 1) - Ginf (x + 1, y + 1)) - dxH) - ((Ginf (x, y) - Ginf (x + 1, y)) - dxH) := by ring
    rw [heq]
    have h1 := abs_sub ((Ginf (x, y + 1) - Ginf (x + 1, y + 1)) - dxH) ((Ginf (x, y) - Ginf (x + 1, y)) - dxH)
    have h2 : 601000 / r ^ 3 + 601000 / r ^ 3 ≤ 2000000 / r ^ 3 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · have hf0 := Ginf_fine_err hm hy0 hrc ⟨hi0, hilt.le⟩ ⟨hj0, hjlt.le⟩
    have hf1 := Ginf_fine_err hm hy0 hrc ⟨by omega, by omega⟩ ⟨hj0, hjlt.le⟩ (i := i + 1)
    rw [hXeq, hYeq] at hf0
    rw [show (m : ℤ) * x + (i + 1) = X + 1 by omega, hYeq] at hf1
    set u : ℝ := (i : ℝ) / (m : ℝ)
    set v : ℝ := (j : ℝ) / (m : ℝ)
    set h : ℝ := 1 / (m : ℝ)
    have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast hi0) hm_pos.le
    have hu1 : u ≤ 1 := by dsimp [u]; rw [div_le_one hm_pos]; exact_mod_cast hilt.le
    have hv0 : 0 ≤ v := div_nonneg (by exact_mod_cast hj0) hm_pos.le
    have hv1 : v ≤ 1 := by dsimp [v]; rw [div_le_one hm_pos]; exact_mod_cast hjlt.le
    have hh0 : 0 < h := by positivity
    have hh1 : h ≤ 1 := by dsimp [h]; rw [div_le_one hm_pos]; exact_mod_cast hm
    have hhd := dipoleH_hdiff_err (by exact_mod_cast hy0) hr4 hu0 hu1 hv0 hv1 hh0 hh1
    have hhd_eq : (dipoleH ((x : ℝ) + u) ((y : ℝ) + v) - dipoleH ((x : ℝ) + u + h) ((y : ℝ) + v)) / h =
        (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)) -
        (m : ℝ) * dipoleH ((x : ℝ) + ((i + 1 : ℤ) : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)) := by
      have hi1 : (x : ℝ) + u + h = (x : ℝ) + ((i + 1 : ℤ) : ℝ) / (m : ℝ) := by
        dsimp [u, h]; push_cast; field_simp [hm_pos.ne']; ring
      rw [hi1]; dsimp [u, v, h]; field_simp [hm_pos.ne']
    rw [hhd_eq] at hhd
    have hfine_dxH : |(m : ℝ) ^ 2 * (Ginf (X, Y) - Ginf (X + 1, Y)) - dxH| ≤ 601000 / r ^ 3 := by
      have h1 : 300000 / ((m : ℝ) * r ^ 3) ≤ 300000 / r ^ 3 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : r ^ 3 ≤ (m : ℝ) * r ^ 3 := by nlinarith [pow_pos hr_pos 3]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) this
      have heq : (m : ℝ) ^ 2 * (Ginf (X, Y) - Ginf (X + 1, Y)) - dxH =
          (((m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))) -
           ((m : ℝ) ^ 2 * Ginf (X + 1, Y) - (m : ℝ) * dipoleH ((x : ℝ) + ((i + 1 : ℤ) : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)))) +
          (((m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)) -
            (m : ℝ) * dipoleH ((x : ℝ) + ((i + 1 : ℤ) : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))) - dxH) := by ring
      rw [heq]
      have ha1 := abs_add_le
        (((m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))) -
         ((m : ℝ) ^ 2 * Ginf (X + 1, Y) - (m : ℝ) * dipoleH ((x : ℝ) + ((i + 1 : ℤ) : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))))
        (((m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)) -
          (m : ℝ) * dipoleH ((x : ℝ) + ((i + 1 : ℤ) : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ))) - dxH)
      have ha2 := abs_sub
        ((m : ℝ) ^ 2 * Ginf (X, Y) - (m : ℝ) * dipoleH ((x : ℝ) + (i : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)))
        ((m : ℝ) ^ 2 * Ginf (X + 1, Y) - (m : ℝ) * dipoleH ((x : ℝ) + ((i + 1 : ℤ) : ℝ) / (m : ℝ)) ((y : ℝ) + (j : ℝ) / (m : ℝ)))
      have hsum : 300000 / r ^ 3 + 300000 / r ^ 3 + 1000 / r ^ 3 = 601000 / r ^ 3 := by ring
      linarith
    have href_dxH : |(refineR m Ginf (X, Y) - refineR m Ginf (X + 1, Y)) - dxH| ≤ 601000 / r ^ 3 := by
      rw [refineR_hdiff hm Ginf X Y]
      have hw : (((m : ℤ) - j : ℤ) : ℝ) / (m : ℝ) + ((j : ℤ) : ℝ) / (m : ℝ) = 1 := by
        push_cast; field_simp [hm_pos.ne']; ring
      have hw1 : 0 ≤ (((m : ℤ) - j : ℤ) : ℝ) / (m : ℝ) :=
        div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (m : ℤ) - j)) hm_pos.le
      have hw2 : 0 ≤ ((j : ℤ) : ℝ) / (m : ℝ) := div_nonneg (by exact_mod_cast hj0) hm_pos.le
      have heq : ((((m : ℤ) - j : ℤ) : ℝ) / (m : ℝ) * (Ginf (x, y) - Ginf (x + 1, y)) +
          ((j : ℤ) : ℝ) / (m : ℝ) * (Ginf (x, y + 1) - Ginf (x + 1, y + 1))) - dxH =
          (((m : ℤ) - j : ℤ) : ℝ) / (m : ℝ) * ((Ginf (x, y) - Ginf (x + 1, y)) - dxH) +
          ((j : ℤ) : ℝ) / (m : ℝ) * ((Ginf (x, y + 1) - Ginf (x + 1, y + 1)) - dxH) := by
        linear_combination dxH * hw
      change |((((m : ℤ) - j : ℤ) : ℝ) / (m : ℝ) * (Ginf (x, y) - Ginf (x + 1, y)) +
          ((j : ℤ) : ℝ) / (m : ℝ) * (Ginf (x, y + 1) - Ginf (x + 1, y + 1))) - dxH| ≤ _
      rw [heq]
      have htri := abs_add_le
        ((((m : ℤ) - j : ℤ) : ℝ) / (m : ℝ) * ((Ginf (x, y) - Ginf (x + 1, y)) - dxH))
        (((j : ℤ) : ℝ) / (m : ℝ) * ((Ginf (x, y + 1) - Ginf (x + 1, y + 1)) - dxH))
      rw [abs_mul, abs_of_nonneg hw1, abs_mul, abs_of_nonneg hw2] at htri
      have t1 := mul_le_mul_of_nonneg_left hc0 hw1
      have t2 := mul_le_mul_of_nonneg_left hc1 hw2
      have hcomb : (((m : ℤ) - j : ℤ) : ℝ) / (m : ℝ) * (601000 / r ^ 3) +
          ((j : ℤ) : ℝ) / (m : ℝ) * (601000 / r ^ 3) = 601000 / r ^ 3 := by
        rw [← add_mul, hw, one_mul]
      linarith
    have heq : (m : ℝ) ^ 2 * (Ginf (X, Y) - Ginf (X + 1, Y)) -
        (refineR m Ginf (X, Y) - refineR m Ginf (X + 1, Y)) =
        ((m : ℝ) ^ 2 * (Ginf (X, Y) - Ginf (X + 1, Y)) - dxH) -
        ((refineR m Ginf (X, Y) - refineR m Ginf (X + 1, Y)) - dxH) := by ring
    rw [heq]
    have h1 := abs_sub ((m : ℝ) ^ 2 * (Ginf (X, Y) - Ginf (X + 1, Y)) - dxH)
      ((refineR m Ginf (X, Y) - refineR m Ginf (X + 1, Y)) - dxH)
    have h2 : 601000 / r ^ 3 + 601000 / r ^ 3 ≤ 2000000 / r ^ 3 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

/-! ### 3. Cutoff `cutChi`, shell `r⁻⁶` sum bound, and the main renormalization theorem -/

end RotorLog
end
#print axioms RotorLog.refineR_vdiff
#print axioms RotorLog.refineR_hdiff
#print axioms RotorLog.Ginf_refine_val_err
#print axioms RotorLog.Ginf_vgrad_bounds
#print axioms RotorLog.Ginf_hgrad_bounds
