import DipoleField

noncomputable section
namespace RotorLog
open Real MeasureTheory

/-- Extension of `Ginf_dipole_err` to `y = 0` (where both `Ginf` and `dipoleH` vanish). -/
lemma Ginf_dipole_err_nonneg {x y : ℤ} (hy : 0 ≤ y) :
    |Ginf (x, y) - dipoleH (x : ℝ) (y : ℝ)| ≤
      100000 / (max |(x : ℝ)| (y : ℝ)) ^ 3 := by
  by_cases hy0 : y = 0
  · subst hy0
    rw [Ginf_zero (p := (x, 0)) le_rfl]
    simp [dipoleH]
    positivity
  · exact Ginf_dipole_err (by omega)

/-- Exact degree-`-1` homogeneity of `dipoleH`. -/
lemma dipoleH_homog {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    m * dipoleH (m * x) (m * y) = dipoleH x y := by
  unfold dipoleH
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx0; subst hy0; simp
  · have hden : (m * x) ^ 2 + (m * y) ^ 2 = m ^ 2 * (x ^ 2 + y ^ 2) := by ring
    rw [hden]
    field_simp [hm.ne', hxy]

/-- Quadratic Taylor remainder of `dipoleH` on a unit square `[x, x+1] × [y, y+1]` at `r = max |x| y ≥ 4`. -/
lemma dipoleH_taylor_err {x y u v : ℝ} (hy : 0 ≤ y) (hr : 4 ≤ max |x| y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |dipoleH (x + u) (y + v) -
      (dipoleH x y + u * (-2 * x * y / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) +
        v * ((x ^ 2 - y ^ 2) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)))| ≤
      100 / (max |x| y) ^ 3 := by
  set r : ℝ := max |x| y
  have hr_pos : 0 < r := by linarith
  have hx_le : |x| ≤ r := le_max_left _ _
  have hy_le : y ≤ r := le_max_right _ _
  set D : ℝ := x ^ 2 + y ^ 2
  set D' : ℝ := (x + u) ^ 2 + (y + v) ^ 2
  have hD_lo : r ^ 2 ≤ D := by
    rcases le_total |x| y with h | h
    · rw [show r = y from max_eq_right h]; nlinarith [sq_nonneg x]
    · rw [show r = |x| from max_eq_left h, sq_abs]; nlinarith [sq_nonneg y]
  have hD_hi : D ≤ 2 * r ^ 2 := by
    have hx2 : x ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    nlinarith
  have hD'_lo : r ^ 2 / 4 ≤ D' := by
    rcases le_total |x| y with h | h
    · have hr_eq : r = y := max_eq_right h
      nlinarith [sq_nonneg (x + u), hr_eq]
    · have hr_eq : r = |x| := max_eq_left h
      have hxu : r / 2 ≤ |x + u| := by
        have htri : |x| - |u| ≤ |x + u| := by
          have := abs_add_le (x + u) (-u)
          simp only [add_neg_cancel_right, abs_neg] at this
          linarith
        rw [abs_of_nonneg hu0] at htri; linarith
      have hxu2 : (r / 2) ^ 2 ≤ (x + u) ^ 2 := by
        rw [← sq_abs (x + u)]; nlinarith
      nlinarith [sq_nonneg (y + v)]
  have hD_pos : 0 < D := by nlinarith
  have hD'_pos : 0 < D' := by nlinarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hid : dipoleH (x + u) (y + v) -
      (dipoleH x y + u * (-2 * x * y / (Real.pi * D ^ 2)) +
        v * ((x ^ 2 - y ^ 2) / (Real.pi * D ^ 2))) =
      (-y * (u ^ 2 + v ^ 2) * D +
        (2 * x * y * u - (x ^ 2 - y ^ 2) * v) * (2 * x * u + 2 * y * v + u ^ 2 + v ^ 2)) /
      (Real.pi * D ^ 2 * D') := by
    unfold dipoleH
    dsimp only [D, D']
    have hD_ne : x ^ 2 + y ^ 2 ≠ 0 := hD_pos.ne'
    have hD'_ne : (x + u) ^ 2 + (y + v) ^ 2 ≠ 0 := hD'_pos.ne'
    field_simp [Real.pi_ne_zero, hD_ne, hD'_ne]
    ring
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < Real.pi * D ^ 2 * D')]
  have hnum : |-y * (u ^ 2 + v ^ 2) * D +
      (2 * x * y * u - (x ^ 2 - y ^ 2) * v) * (2 * x * u + 2 * y * v + u ^ 2 + v ^ 2)| ≤ 25 * r ^ 3 := by
    have ht1 : |-y * (u ^ 2 + v ^ 2) * D| ≤ 4 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hy, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 + v ^ 2),
        abs_of_pos hD_pos]
      have huv : u ^ 2 + v ^ 2 ≤ 2 := by nlinarith
      calc y * (u ^ 2 + v ^ 2) * D ≤ (r * 2) * (2 * r ^ 2) :=
            mul_le_mul (mul_le_mul hy_le huv (by positivity) hr_pos.le) hD_hi hD_pos.le (by positivity)
        _ = 4 * r ^ 3 := by ring
    have ht2a : |2 * x * y * u - (x ^ 2 - y ^ 2) * v| ≤ 3 * r ^ 2 := by
      have h1 : |2 * x * y * u| ≤ 2 * r ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg hy, abs_of_nonneg hu0]
        calc 2 * |x| * y * u ≤ (2 * r * r) * 1 :=
              mul_le_mul (mul_le_mul (by linarith) hy_le hy (by positivity)) hu1 hu0 (by positivity)
          _ = 2 * r ^ 2 := by ring
      have h2 : |(x ^ 2 - y ^ 2) * v| ≤ r ^ 2 := by
        rw [abs_mul, abs_of_nonneg hv0]
        have hx2 : x ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        have hxy2 : |x ^ 2 - y ^ 2| ≤ r ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg y]⟩
        nlinarith
      linarith [abs_sub (2 * x * y * u) ((x ^ 2 - y ^ 2) * v)]
    have ht2b : |2 * x * u + 2 * y * v + u ^ 2 + v ^ 2| ≤ 5 * r := by
      have h1 : |2 * x * u| ≤ 2 * r := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hu0]
        nlinarith [abs_nonneg x]
      have h2 : |2 * y * v| ≤ 2 * r := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hy, abs_of_nonneg hv0]
        nlinarith
      have h3 : |u ^ 2 + v ^ 2| ≤ r := by
        rw [abs_of_nonneg (by positivity : 0 ≤ u ^ 2 + v ^ 2)]; nlinarith
      have ha1 := abs_add_le (2 * x * u + 2 * y * v) (u ^ 2 + v ^ 2)
      have ha2 := abs_add_le (2 * x * u) (2 * y * v)
      have hrew : 2 * x * u + 2 * y * v + u ^ 2 + v ^ 2 = (2 * x * u + 2 * y * v) + (u ^ 2 + v ^ 2) := by ring
      rw [hrew]; linarith
    have ht2 : |(2 * x * y * u - (x ^ 2 - y ^ 2) * v) * (2 * x * u + 2 * y * v + u ^ 2 + v ^ 2)| ≤ 15 * r ^ 3 := by
      rw [abs_mul]
      calc _ ≤ (3 * r ^ 2) * (5 * r) := mul_le_mul ht2a ht2b (abs_nonneg _) (by positivity)
        _ = 15 * r ^ 3 := by ring
    linarith [abs_add_le (-y * (u ^ 2 + v ^ 2) * D)
      ((2 * x * y * u - (x ^ 2 - y ^ 2) * v) * (2 * x * u + 2 * y * v + u ^ 2 + v ^ 2)),
      pow_pos hr_pos 3]
  have hden : (3 / 4) * r ^ 6 ≤ Real.pi * D ^ 2 * D' := by
    have hD2 : r ^ 4 ≤ D ^ 2 := by
      calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
        _ ≤ D * D := mul_le_mul hD_lo hD_lo (by positivity) hD_pos.le
        _ = D ^ 2 := by ring
    have hDD : r ^ 6 / 4 ≤ D ^ 2 * D' := by
      calc r ^ 6 / 4 = r ^ 4 * (r ^ 2 / 4) := by ring
        _ ≤ D ^ 2 * D' := mul_le_mul hD2 hD'_lo (by positivity) (by positivity)
    calc (3 / 4) * r ^ 6 = 3 * (r ^ 6 / 4) := by ring
      _ ≤ Real.pi * (D ^ 2 * D') := mul_le_mul hpi3.le hDD (by positivity) Real.pi_pos.le
      _ = Real.pi * D ^ 2 * D' := by ring
  calc _ ≤ (25 * r ^ 3) / ((3 / 4) * r ^ 6) := by
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = (100 / 3) / r ^ 3 := by field_simp [hr_pos.ne']; ring
    _ ≤ 100 / r ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma dipoleH_shift_bounds {x y u v : ℝ} (hy : 0 ≤ y) (hr : 4 ≤ max |x| y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let r := max |x| y
    let X := x + u
    let Y := y + v
    let d := x ^ 2 + y ^ 2
    let D := X ^ 2 + Y ^ 2
    0 < r ∧ 0 ≤ Y ∧ |X| ≤ (5 / 4) * r ∧ Y ≤ (5 / 4) * r ∧
    r ^ 2 ≤ d ∧ d ≤ 2 * r ^ 2 ∧ r ^ 2 / 4 ≤ D ∧ D ≤ 4 * r ^ 2 ∧ |D - d| ≤ 5 * r := by
  intro r X Y d D
  have hr_pos : 0 < r := by linarith
  have hx_le : |x| ≤ r := le_max_left _ _
  have hy_le : y ≤ r := le_max_right _ _
  have hY0 : 0 ≤ Y := by dsimp [Y]; linarith
  have hX_le : |X| ≤ (5 / 4) * r := by
    calc |x + u| ≤ |x| + |u| := abs_add_le x u
      _ = |x| + u := by rw [abs_of_nonneg hu0]
      _ ≤ r + 1 := by linarith
      _ ≤ (5 / 4) * r := by linarith
  have hY_le : Y ≤ (5 / 4) * r := by dsimp [Y]; linarith
  have hd_lo : r ^ 2 ≤ d := by
    rcases le_total |x| y with h' | h'
    · rw [show r = y from max_eq_right h']; dsimp [d]; linarith [sq_nonneg x]
    · rw [show r = |x| from max_eq_left h', sq_abs]; dsimp [d]; linarith [sq_nonneg y]
  have hd_hi : d ≤ 2 * r ^ 2 := by
    have hx2 : x ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]
      calc |x| ^ 2 = |x| * |x| := by ring
        _ ≤ r * r := mul_le_mul hx_le hx_le (abs_nonneg _) hr_pos.le
        _ = r ^ 2 := by ring
    have hy2 : y ^ 2 ≤ r ^ 2 := by
      calc y ^ 2 = y * y := by ring
        _ ≤ r * r := mul_le_mul hy_le hy_le hy hr_pos.le
        _ = r ^ 2 := by ring
    dsimp [d]; linarith
  have hD_lo : r ^ 2 / 4 ≤ D := by
    rcases le_total |x| y with h' | h'
    · have hreq : r = y := max_eq_right h'
      have hY2 : y ^ 2 ≤ Y ^ 2 := by
        calc y ^ 2 = y * y := by ring
          _ ≤ Y * Y := mul_le_mul (by dsimp [Y]; linarith) (by dsimp [Y]; linarith) hy hY0
          _ = Y ^ 2 := by ring
      have : r ^ 2 / 4 ≤ y ^ 2 := by rw [hreq]; linarith [sq_nonneg y]
      dsimp [D]; linarith [sq_nonneg X]
    · have hr_eq : r = |x| := max_eq_left h'
      have hXu : r / 2 ≤ |X| := by
        have := abs_add_le (x + u) (-u)
        simp only [add_neg_cancel_right, abs_neg] at this
        rw [abs_of_nonneg hu0] at this; dsimp [X]; linarith
      have hX2 : r ^ 2 / 4 ≤ X ^ 2 := by
        rw [← sq_abs X]
        calc r ^ 2 / 4 = (r / 2) * (r / 2) := by ring
          _ ≤ |X| * |X| := mul_le_mul hXu hXu (by positivity) (abs_nonneg _)
          _ = |X| ^ 2 := by ring
      dsimp [D]; linarith [sq_nonneg Y]
  have hD_hi : D ≤ 4 * r ^ 2 := by
    have hX2 : X ^ 2 ≤ (25 / 16) * r ^ 2 := by
      rw [← sq_abs X]
      calc |X| ^ 2 = |X| * |X| := by ring
        _ ≤ ((5 / 4) * r) * ((5 / 4) * r) := mul_le_mul hX_le hX_le (abs_nonneg _) (by positivity)
        _ = (25 / 16) * r ^ 2 := by ring
    have hY2 : Y ^ 2 ≤ (25 / 16) * r ^ 2 := by
      calc Y ^ 2 = Y * Y := by ring
        _ ≤ ((5 / 4) * r) * ((5 / 4) * r) := mul_le_mul hY_le hY_le hY0 (by positivity)
        _ = (25 / 16) * r ^ 2 := by ring
    dsimp [D]; linarith [sq_nonneg r]
  have hDd : |D - d| ≤ 5 * r := by
    have heq : D - d = (2 * x * u + 2 * y * v) + (u ^ 2 + v ^ 2) := by dsimp [D, d, X, Y]; ring
    rw [heq]
    have h1 : |2 * x * u| ≤ 2 * r := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hu0]
      calc 2 * |x| * u ≤ (2 * r) * 1 := mul_le_mul (by linarith) hu1 hu0 (by positivity)
        _ = 2 * r := by ring
    have h2 : |2 * y * v| ≤ 2 * r := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hy, abs_of_nonneg hv0]
      calc 2 * y * v ≤ (2 * r) * 1 := mul_le_mul (by linarith) hv1 hv0 (by positivity)
        _ = 2 * r := by ring
    have h3 : |u ^ 2 + v ^ 2| ≤ r := by
      have hu2 : u ^ 2 ≤ 1 := by
        calc u ^ 2 = u * u := by ring
          _ ≤ 1 * 1 := mul_le_mul hu1 hu1 hu0 zero_le_one
          _ = 1 := by norm_num
      have hv2 : v ^ 2 ≤ 1 := by
        calc v ^ 2 = v * v := by ring
          _ ≤ 1 * 1 := mul_le_mul hv1 hv1 hv0 zero_le_one
          _ = 1 := by norm_num
      rw [abs_of_nonneg (by positivity : 0 ≤ u ^ 2 + v ^ 2)]; linarith
    linarith [abs_add_le (2 * x * u + 2 * y * v) (u ^ 2 + v ^ 2), abs_add_le (2 * x * u) (2 * y * v)]
  exact ⟨hr_pos, hY0, hX_le, hY_le, hd_lo, hd_hi, hD_lo, hD_hi, hDd⟩

private lemma dipoleH_vdiff_partA {X Y h r : ℝ} (hr : 4 ≤ r) (hY0 : 0 ≤ Y)
    (hX_le : |X| ≤ (5 / 4) * r) (hY_le : Y ≤ (5 / 4) * r)
    (hD_lo : r ^ 2 / 4 ≤ X ^ 2 + Y ^ 2) (hD_hi : X ^ 2 + Y ^ 2 ≤ 4 * r ^ 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    |(dipoleH X (Y + h) - dipoleH X Y) / h - (X ^ 2 - Y ^ 2) / (Real.pi * (X ^ 2 + Y ^ 2) ^ 2)| ≤
      300 / r ^ 3 := by
  have hr_pos : 0 < r := by linarith
  set D : ℝ := X ^ 2 + Y ^ 2
  set D1 : ℝ := X ^ 2 + (Y + h) ^ 2
  have hD_pos : 0 < D := by
    have : 0 < r ^ 2 / 4 := by positivity
    linarith
  have hD1_lo : r ^ 2 / 4 ≤ D1 := by
    have hY1 : Y ^ 2 ≤ (Y + h) ^ 2 := by
      calc Y ^ 2 = Y * Y := by ring
        _ ≤ (Y + h) * (Y + h) := mul_le_mul (by linarith) (by linarith) hY0 (by linarith)
        _ = (Y + h) ^ 2 := by ring
    dsimp [D1]; linarith
  have hD1_pos : 0 < D1 := by
    have : 0 < r ^ 2 / 4 := by positivity
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hid : (dipoleH X (Y + h) - dipoleH X Y) / h - (X ^ 2 - Y ^ 2) / (Real.pi * D ^ 2) =
      (-Y * h * D - (X ^ 2 - Y ^ 2) * (2 * Y * h + h ^ 2)) / (Real.pi * D ^ 2 * D1) := by
    unfold dipoleH; dsimp only [D, D1]
    have hD_ne : X ^ 2 + Y ^ 2 ≠ 0 := hD_pos.ne'
    have hD1_ne : X ^ 2 + (Y + h) ^ 2 ≠ 0 := hD1_pos.ne'
    field_simp [Real.pi_ne_zero, hh0.ne', hD_ne, hD1_ne]; ring
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < Real.pi * D ^ 2 * D1)]
  have hX2 : X ^ 2 ≤ 2 * r ^ 2 := by
    rw [← sq_abs X]
    calc |X| ^ 2 = |X| * |X| := by ring
      _ ≤ ((5 / 4) * r) * ((5 / 4) * r) := mul_le_mul hX_le hX_le (abs_nonneg _) (by positivity)
      _ = (25 / 16) * r ^ 2 := by ring
      _ ≤ 2 * r ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg r)
  have hY2 : Y ^ 2 ≤ 2 * r ^ 2 := by
    calc Y ^ 2 = Y * Y := by ring
      _ ≤ ((5 / 4) * r) * ((5 / 4) * r) := mul_le_mul hY_le hY_le hY0 (by positivity)
      _ = (25 / 16) * r ^ 2 := by ring
      _ ≤ 2 * r ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg r)
  have hXY : |X ^ 2 - Y ^ 2| ≤ 2 * r ^ 2 := abs_le.mpr ⟨by linarith [sq_nonneg X], by linarith [sq_nonneg Y]⟩
  have hnum : |-Y * h * D - (X ^ 2 - Y ^ 2) * (2 * Y * h + h ^ 2)| ≤ 12 * r ^ 3 := by
    have t1 : |-Y * h * D| ≤ 5 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hY0, abs_of_pos hh0, abs_of_pos hD_pos]
      calc Y * h * D ≤ ((5 / 4) * r * 1) * (4 * r ^ 2) :=
            mul_le_mul (mul_le_mul hY_le hh1 hh0.le (by positivity)) hD_hi hD_pos.le (by positivity)
        _ = 5 * r ^ 3 := by ring
    have t2 : |(X ^ 2 - Y ^ 2) * (2 * Y * h + h ^ 2)| ≤ 7 * r ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Y * h + h ^ 2)]
      have hYh : 2 * Y * h ≤ (5 / 2) * r := by
        calc 2 * Y * h ≤ (2 * ((5 / 4) * r)) * 1 := mul_le_mul (by linarith) hh1 hh0.le (by positivity)
          _ = (5 / 2) * r := by ring
      have hh2 : h ^ 2 ≤ 1 := by
        calc h ^ 2 = h * h := by ring
          _ ≤ 1 * 1 := mul_le_mul hh1 hh1 hh0.le zero_le_one
          _ = 1 := by norm_num
      have hb : 2 * Y * h + h ^ 2 ≤ 3 * r := by linarith
      calc |X ^ 2 - Y ^ 2| * (2 * Y * h + h ^ 2) ≤ (2 * r ^ 2) * (3 * r) :=
            mul_le_mul hXY hb (by positivity) (by positivity)
        _ = 6 * r ^ 3 := by ring
        _ ≤ 7 * r ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith [abs_sub (-Y * h * D) ((X ^ 2 - Y ^ 2) * (2 * Y * h + h ^ 2))]
  have hden : (3 / 64) * r ^ 6 ≤ Real.pi * D ^ 2 * D1 := by
    have hD2 : r ^ 4 / 16 ≤ D ^ 2 := by
      calc r ^ 4 / 16 = (r ^ 2 / 4) * (r ^ 2 / 4) := by ring
        _ ≤ D * D := mul_le_mul hD_lo hD_lo (by positivity) hD_pos.le
        _ = D ^ 2 := by ring
    have hDD1 : r ^ 6 / 64 ≤ D ^ 2 * D1 := by
      calc r ^ 6 / 64 = (r ^ 4 / 16) * (r ^ 2 / 4) := by ring
        _ ≤ D ^ 2 * D1 := mul_le_mul hD2 hD1_lo (by positivity) (by positivity)
    calc (3 / 64) * r ^ 6 = 3 * (r ^ 6 / 64) := by ring
      _ ≤ Real.pi * (D ^ 2 * D1) := mul_le_mul hpi3.le hDD1 (by positivity) Real.pi_pos.le
      _ = Real.pi * D ^ 2 * D1 := by ring
  calc _ ≤ (12 * r ^ 3) / ((3 / 64) * r ^ 6) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = 256 / r ^ 3 := by field_simp [hr_pos.ne']; ring
    _ ≤ 300 / r ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma dipoleH_vdiff_partB {x y u v r : ℝ} (hy : 0 ≤ y) (hr : 4 ≤ r)
    (hx_le : |x| ≤ r) (hy_le : y ≤ r)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hd_lo : r ^ 2 ≤ x ^ 2 + y ^ 2) (hd_hi : x ^ 2 + y ^ 2 ≤ 2 * r ^ 2)
    (hD_lo : r ^ 2 / 4 ≤ (x + u) ^ 2 + (y + v) ^ 2) (hD_hi : (x + u) ^ 2 + (y + v) ^ 2 ≤ 4 * r ^ 2)
    (hDd : |(x + u) ^ 2 + (y + v) ^ 2 - (x ^ 2 + y ^ 2)| ≤ 5 * r) :
    |((x + u) ^ 2 - (y + v) ^ 2) / (Real.pi * ((x + u) ^ 2 + (y + v) ^ 2) ^ 2) -
      (x ^ 2 - y ^ 2) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)| ≤ 700 / r ^ 3 := by
  have hr_pos : 0 < r := by linarith
  set X : ℝ := x + u
  set Y : ℝ := y + v
  set d : ℝ := x ^ 2 + y ^ 2
  set D : ℝ := X ^ 2 + Y ^ 2
  have hd_pos : 0 < d := by
    have : 0 < r ^ 2 := by positivity
    linarith
  have hD_pos : 0 < D := by
    have : 0 < r ^ 2 / 4 := by positivity
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hid : (X ^ 2 - Y ^ 2) / (Real.pi * D ^ 2) - (x ^ 2 - y ^ 2) / (Real.pi * d ^ 2) =
      (((X ^ 2 - Y ^ 2) - (x ^ 2 - y ^ 2)) * d ^ 2 - (x ^ 2 - y ^ 2) * (D - d) * (D + d)) /
      (Real.pi * D ^ 2 * d ^ 2) := by
    field_simp [Real.pi_ne_zero, hD_pos.ne', hd_pos.ne']; ring
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < Real.pi * D ^ 2 * d ^ 2)]
  have hdiff1 : |(X ^ 2 - Y ^ 2) - (x ^ 2 - y ^ 2)| ≤ 5 * r := by
    have heq : (X ^ 2 - Y ^ 2) - (x ^ 2 - y ^ 2) = (2 * x * u - 2 * y * v) + (u ^ 2 - v ^ 2) := by
      dsimp [X, Y]; ring
    rw [heq]
    have h1 : |2 * x * u| ≤ 2 * r := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hu0]
      calc 2 * |x| * u ≤ (2 * r) * 1 := mul_le_mul (by linarith) hu1 hu0 (by positivity)
        _ = 2 * r := by ring
    have h2 : |2 * y * v| ≤ 2 * r := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hy, abs_of_nonneg hv0]
      calc 2 * y * v ≤ (2 * r) * 1 := mul_le_mul (by linarith) hv1 hv0 (by positivity)
        _ = 2 * r := by ring
    have hu2 : u ^ 2 ≤ 1 := by
      calc u ^ 2 = u * u := by ring
        _ ≤ 1 * 1 := mul_le_mul hu1 hu1 hu0 zero_le_one
        _ = 1 := by norm_num
    have hv2 : v ^ 2 ≤ 1 := by
      calc v ^ 2 = v * v := by ring
        _ ≤ 1 * 1 := mul_le_mul hv1 hv1 hv0 zero_le_one
        _ = 1 := by norm_num
    have h3 : |u ^ 2 - v ^ 2| ≤ r := abs_le.mpr ⟨by linarith [sq_nonneg u], by linarith [sq_nonneg v]⟩
    linarith [abs_add_le (2 * x * u - 2 * y * v) (u ^ 2 - v ^ 2), abs_sub (2 * x * u) (2 * y * v)]
  have hxy2 : |x ^ 2 - y ^ 2| ≤ r ^ 2 := by
    have hx2 : x ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]
      calc |x| ^ 2 = |x| * |x| := by ring
        _ ≤ r * r := mul_le_mul hx_le hx_le (abs_nonneg _) hr_pos.le
        _ = r ^ 2 := by ring
    have hy2 : y ^ 2 ≤ r ^ 2 := by
      calc y ^ 2 = y * y := by ring
        _ ≤ r * r := mul_le_mul hy_le hy_le hy hr_pos.le
        _ = r ^ 2 := by ring
    exact abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg y]⟩
  have hnum : |((X ^ 2 - Y ^ 2) - (x ^ 2 - y ^ 2)) * d ^ 2 - (x ^ 2 - y ^ 2) * (D - d) * (D + d)| ≤ 50 * r ^ 5 := by
    have t1 : |((X ^ 2 - Y ^ 2) - (x ^ 2 - y ^ 2)) * d ^ 2| ≤ 20 * r ^ 5 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < d ^ 2)]
      have hd2 : d ^ 2 ≤ 4 * r ^ 4 := by
        calc d ^ 2 = d * d := by ring
          _ ≤ (2 * r ^ 2) * (2 * r ^ 2) := mul_le_mul hd_hi hd_hi hd_pos.le (by positivity)
          _ = 4 * r ^ 4 := by ring
      calc _ ≤ (5 * r) * (4 * r ^ 4) := mul_le_mul hdiff1 hd2 (by positivity) (by positivity)
        _ = 20 * r ^ 5 := by ring
    have t2 : |(x ^ 2 - y ^ 2) * (D - d) * (D + d)| ≤ 30 * r ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < D + d)]
      have hsum : D + d ≤ 6 * r ^ 2 := by linarith
      calc _ ≤ (r ^ 2 * (5 * r)) * (6 * r ^ 2) :=
            mul_le_mul (mul_le_mul hxy2 hDd (abs_nonneg _) (by positivity)) hsum (by positivity) (by positivity)
        _ = 30 * r ^ 5 := by ring
    linarith [abs_sub (((X ^ 2 - Y ^ 2) - (x ^ 2 - y ^ 2)) * d ^ 2) ((x ^ 2 - y ^ 2) * (D - d) * (D + d))]
  have hden : (3 / 16) * r ^ 8 ≤ Real.pi * D ^ 2 * d ^ 2 := by
    have hD2 : r ^ 4 / 16 ≤ D ^ 2 := by
      calc r ^ 4 / 16 = (r ^ 2 / 4) * (r ^ 2 / 4) := by ring
        _ ≤ D * D := mul_le_mul hD_lo hD_lo (by positivity) hD_pos.le
        _ = D ^ 2 := by ring
    have hd2 : r ^ 4 ≤ d ^ 2 := by
      calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
        _ ≤ d * d := mul_le_mul hd_lo hd_lo (by positivity) hd_pos.le
        _ = d ^ 2 := by ring
    have hDd2 : r ^ 8 / 16 ≤ D ^ 2 * d ^ 2 := by
      calc r ^ 8 / 16 = (r ^ 4 / 16) * r ^ 4 := by ring
        _ ≤ D ^ 2 * d ^ 2 := mul_le_mul hD2 hd2 (by positivity) (by positivity)
    calc (3 / 16) * r ^ 8 = 3 * (r ^ 8 / 16) := by ring
      _ ≤ Real.pi * (D ^ 2 * d ^ 2) := mul_le_mul hpi3.le hDd2 (by positivity) Real.pi_pos.le
      _ = Real.pi * D ^ 2 * d ^ 2 := by ring
  calc _ ≤ (50 * r ^ 5) / ((3 / 16) * r ^ 8) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = (800 / 3) / r ^ 3 := by field_simp [hr_pos.ne']; ring
    _ ≤ 700 / r ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Vertical finite-difference approximation error of `dipoleH` at `r = max |x| y ≥ 4`. -/
lemma dipoleH_vdiff_err {x y u v h : ℝ} (hy : 0 ≤ y) (hr : 4 ≤ max |x| y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    |(dipoleH (x + u) (y + v + h) - dipoleH (x + u) (y + v)) / h -
      (x ^ 2 - y ^ 2) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)| ≤
      1000 / (max |x| y) ^ 3 := by
  have ⟨_, hY0, hX_le, hY_le, hd_lo, hd_hi, hD_lo, hD_hi, hDd⟩ :=
    dipoleH_shift_bounds hy hr hu0 hu1 hv0 hv1
  have hA := dipoleH_vdiff_partA hr hY0 hX_le hY_le hD_lo hD_hi hh0 hh1
  have hB := dipoleH_vdiff_partB hy hr (le_max_left _ _) (le_max_right _ _)
    hu0 hu1 hv0 hv1 hd_lo hd_hi hD_lo hD_hi hDd
  have hrew : (dipoleH (x + u) (y + v + h) - dipoleH (x + u) (y + v)) / h -
      (x ^ 2 - y ^ 2) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2) =
      ((dipoleH (x + u) (y + v + h) - dipoleH (x + u) (y + v)) / h -
        ((x + u) ^ 2 - (y + v) ^ 2) / (Real.pi * ((x + u) ^ 2 + (y + v) ^ 2) ^ 2)) +
      (((x + u) ^ 2 - (y + v) ^ 2) / (Real.pi * ((x + u) ^ 2 + (y + v) ^ 2) ^ 2) -
        (x ^ 2 - y ^ 2) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans ((add_le_add hA hB).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma dipoleH_hdiff_partA {X Y h r : ℝ} (hr : 4 ≤ r) (hY0 : 0 ≤ Y)
    (hX_le : |X| ≤ (5 / 4) * r) (hY_le : Y ≤ (5 / 4) * r)
    (hD_lo : r ^ 2 / 4 ≤ X ^ 2 + Y ^ 2) (hD_hi : X ^ 2 + Y ^ 2 ≤ 4 * r ^ 2)
    (hD1_lo : r ^ 2 / 4 ≤ (X + h) ^ 2 + Y ^ 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    |(dipoleH X Y - dipoleH (X + h) Y) / h - (2 * X * Y) / (Real.pi * (X ^ 2 + Y ^ 2) ^ 2)| ≤
      350 / r ^ 3 := by
  have hr_pos : 0 < r := by linarith
  set D : ℝ := X ^ 2 + Y ^ 2
  set D1 : ℝ := (X + h) ^ 2 + Y ^ 2
  have hD_pos : 0 < D := by
    have : 0 < r ^ 2 / 4 := by positivity
    linarith
  have hD1_pos : 0 < D1 := by
    have : 0 < r ^ 2 / 4 := by positivity
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hid : (dipoleH X Y - dipoleH (X + h) Y) / h - (2 * X * Y) / (Real.pi * D ^ 2) =
      (Y * h * D - 2 * X * Y * (2 * X * h + h ^ 2)) / (Real.pi * D ^ 2 * D1) := by
    unfold dipoleH; dsimp only [D, D1]
    have hD_ne : X ^ 2 + Y ^ 2 ≠ 0 := hD_pos.ne'
    have hD1_ne : (X + h) ^ 2 + Y ^ 2 ≠ 0 := hD1_pos.ne'
    field_simp [Real.pi_ne_zero, hh0.ne', hD_ne, hD1_ne]; ring
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < Real.pi * D ^ 2 * D1)]
  have hnum : |Y * h * D - 2 * X * Y * (2 * X * h + h ^ 2)| ≤ 16 * r ^ 3 := by
    have t1 : |Y * h * D| ≤ 5 * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hY0, abs_of_pos hh0, abs_of_pos hD_pos]
      calc Y * h * D ≤ ((5 / 4) * r * 1) * (4 * r ^ 2) :=
            mul_le_mul (mul_le_mul hY_le hh1 hh0.le (by positivity)) hD_hi hD_pos.le (by positivity)
        _ = 5 * r ^ 3 := by ring
    have t2a : |2 * X * Y| ≤ (25 / 8) * r ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hY0]
      calc 2 * |X| * Y ≤ (2 * ((5 / 4) * r)) * ((5 / 4) * r) :=
            mul_le_mul (by linarith) hY_le hY0 (by positivity)
        _ = (25 / 8) * r ^ 2 := by ring
    have t2b : |2 * X * h + h ^ 2| ≤ 3 * r := by
      have h1 : |2 * X * h| ≤ (5 / 2) * r := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hh0]
        calc 2 * |X| * h ≤ (2 * ((5 / 4) * r)) * 1 := mul_le_mul (by linarith) hh1 hh0.le (by positivity)
          _ = (5 / 2) * r := by ring
      have h2 : |h ^ 2| ≤ (1 / 2) * r := by
        have hh2 : h ^ 2 ≤ 1 := by
          calc h ^ 2 = h * h := by ring
            _ ≤ 1 * 1 := mul_le_mul hh1 hh1 hh0.le zero_le_one
            _ = 1 := by norm_num
        rw [abs_of_pos (by positivity : 0 < h ^ 2)]; linarith
      linarith [abs_add_le (2 * X * h) (h ^ 2)]
    have t2 : |2 * X * Y * (2 * X * h + h ^ 2)| ≤ 11 * r ^ 3 := by
      rw [abs_mul]
      calc _ ≤ ((25 / 8) * r ^ 2) * (3 * r) := mul_le_mul t2a t2b (abs_nonneg _) (by positivity)
        _ = (75 / 8) * r ^ 3 := by ring
        _ ≤ 11 * r ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith [abs_sub (Y * h * D) (2 * X * Y * (2 * X * h + h ^ 2))]
  have hden : (3 / 64) * r ^ 6 ≤ Real.pi * D ^ 2 * D1 := by
    have hD2 : r ^ 4 / 16 ≤ D ^ 2 := by
      calc r ^ 4 / 16 = (r ^ 2 / 4) * (r ^ 2 / 4) := by ring
        _ ≤ D * D := mul_le_mul hD_lo hD_lo (by positivity) hD_pos.le
        _ = D ^ 2 := by ring
    have hDD1 : r ^ 6 / 64 ≤ D ^ 2 * D1 := by
      calc r ^ 6 / 64 = (r ^ 4 / 16) * (r ^ 2 / 4) := by ring
        _ ≤ D ^ 2 * D1 := mul_le_mul hD2 hD1_lo (by positivity) (by positivity)
    calc (3 / 64) * r ^ 6 = 3 * (r ^ 6 / 64) := by ring
      _ ≤ Real.pi * (D ^ 2 * D1) := mul_le_mul hpi3.le hDD1 (by positivity) Real.pi_pos.le
      _ = Real.pi * D ^ 2 * D1 := by ring
  calc _ ≤ (16 * r ^ 3) / ((3 / 64) * r ^ 6) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = (1024 / 3) / r ^ 3 := by field_simp [hr_pos.ne']; ring
    _ ≤ 350 / r ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma dipoleH_hdiff_partB {x y u v r : ℝ} (hy : 0 ≤ y) (hr : 4 ≤ r)
    (hx_le : |x| ≤ r) (hy_le : y ≤ r)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hd_lo : r ^ 2 ≤ x ^ 2 + y ^ 2) (hd_hi : x ^ 2 + y ^ 2 ≤ 2 * r ^ 2)
    (hD_lo : r ^ 2 / 4 ≤ (x + u) ^ 2 + (y + v) ^ 2) (hD_hi : (x + u) ^ 2 + (y + v) ^ 2 ≤ 4 * r ^ 2)
    (hDd : |(x + u) ^ 2 + (y + v) ^ 2 - (x ^ 2 + y ^ 2)| ≤ 5 * r) :
    |(2 * (x + u) * (y + v)) / (Real.pi * ((x + u) ^ 2 + (y + v) ^ 2) ^ 2) -
      (2 * x * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)| ≤ 650 / r ^ 3 := by
  have hr_pos : 0 < r := by linarith
  set X : ℝ := x + u
  set Y : ℝ := y + v
  set d : ℝ := x ^ 2 + y ^ 2
  set D : ℝ := X ^ 2 + Y ^ 2
  have hd_pos : 0 < d := by
    have : 0 < r ^ 2 := by positivity
    linarith
  have hD_pos : 0 < D := by
    have : 0 < r ^ 2 / 4 := by positivity
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hid : (2 * X * Y) / (Real.pi * D ^ 2) - (2 * x * y) / (Real.pi * d ^ 2) =
      ((2 * X * Y - 2 * x * y) * d ^ 2 - (2 * x * y) * (D - d) * (D + d)) /
      (Real.pi * D ^ 2 * d ^ 2) := by
    field_simp [Real.pi_ne_zero, hD_pos.ne', hd_pos.ne']; ring
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < Real.pi * D ^ 2 * d ^ 2)]
  have hdiff1 : |2 * X * Y - 2 * x * y| ≤ 5 * r := by
    have heq : 2 * X * Y - 2 * x * y = (2 * x * v + 2 * y * u) + 2 * u * v := by dsimp [X, Y]; ring
    rw [heq]
    have h1 : |2 * x * v| ≤ 2 * r := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hv0]
      calc 2 * |x| * v ≤ (2 * r) * 1 := mul_le_mul (by linarith) hv1 hv0 (by positivity)
        _ = 2 * r := by ring
    have h2 : |2 * y * u| ≤ 2 * r := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hy, abs_of_nonneg hu0]
      calc 2 * y * u ≤ (2 * r) * 1 := mul_le_mul (by linarith) hu1 hu0 (by positivity)
        _ = 2 * r := by ring
    have h3 : |2 * u * v| ≤ r := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * u * v)]
      have huv : u * v ≤ 1 := by
        calc u * v ≤ 1 * 1 := mul_le_mul hu1 hv1 hv0 zero_le_one
          _ = 1 := by norm_num
      linarith
    linarith [abs_add_le (2 * x * v + 2 * y * u) (2 * u * v), abs_add_le (2 * x * v) (2 * y * u)]
  have h2xy : |2 * x * y| ≤ 2 * r ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hy]
    calc 2 * |x| * y ≤ (2 * r) * r := mul_le_mul (by linarith) hy_le hy (by positivity)
      _ = 2 * r ^ 2 := by ring
  have hnum : |(2 * X * Y - 2 * x * y) * d ^ 2 - (2 * x * y) * (D - d) * (D + d)| ≤ 80 * r ^ 5 := by
    have t1 : |(2 * X * Y - 2 * x * y) * d ^ 2| ≤ 20 * r ^ 5 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < d ^ 2)]
      have hd2 : d ^ 2 ≤ 4 * r ^ 4 := by
        calc d ^ 2 = d * d := by ring
          _ ≤ (2 * r ^ 2) * (2 * r ^ 2) := mul_le_mul hd_hi hd_hi hd_pos.le (by positivity)
          _ = 4 * r ^ 4 := by ring
      calc _ ≤ (5 * r) * (4 * r ^ 4) := mul_le_mul hdiff1 hd2 (by positivity) (by positivity)
        _ = 20 * r ^ 5 := by ring
    have t2 : |(2 * x * y) * (D - d) * (D + d)| ≤ 60 * r ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < D + d)]
      have hsum : D + d ≤ 6 * r ^ 2 := by linarith
      calc _ ≤ ((2 * r ^ 2) * (5 * r)) * (6 * r ^ 2) :=
            mul_le_mul (mul_le_mul h2xy hDd (abs_nonneg _) (by positivity)) hsum (by positivity) (by positivity)
        _ = 60 * r ^ 5 := by ring
    linarith [abs_sub ((2 * X * Y - 2 * x * y) * d ^ 2) ((2 * x * y) * (D - d) * (D + d))]
  have hden : (3 / 16) * r ^ 8 ≤ Real.pi * D ^ 2 * d ^ 2 := by
    have hD2 : r ^ 4 / 16 ≤ D ^ 2 := by
      calc r ^ 4 / 16 = (r ^ 2 / 4) * (r ^ 2 / 4) := by ring
        _ ≤ D * D := mul_le_mul hD_lo hD_lo (by positivity) hD_pos.le
        _ = D ^ 2 := by ring
    have hd2 : r ^ 4 ≤ d ^ 2 := by
      calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
        _ ≤ d * d := mul_le_mul hd_lo hd_lo (by positivity) hd_pos.le
        _ = d ^ 2 := by ring
    have hDd2 : r ^ 8 / 16 ≤ D ^ 2 * d ^ 2 := by
      calc r ^ 8 / 16 = (r ^ 4 / 16) * r ^ 4 := by ring
        _ ≤ D ^ 2 * d ^ 2 := mul_le_mul hD2 hd2 (by positivity) (by positivity)
    calc (3 / 16) * r ^ 8 = 3 * (r ^ 8 / 16) := by ring
      _ ≤ Real.pi * (D ^ 2 * d ^ 2) := mul_le_mul hpi3.le hDd2 (by positivity) Real.pi_pos.le
      _ = Real.pi * D ^ 2 * d ^ 2 := by ring
  calc _ ≤ (80 * r ^ 5) / ((3 / 16) * r ^ 8) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = (1280 / 3) / r ^ 3 := by field_simp [hr_pos.ne']; ring
    _ ≤ 650 / r ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Horizontal finite-difference approximation error of `dipoleH` at `r = max |x| y ≥ 4`. -/
lemma dipoleH_hdiff_err {x y u v h : ℝ} (hy : 0 ≤ y) (hr : 4 ≤ max |x| y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    |(dipoleH (x + u) (y + v) - dipoleH (x + u + h) (y + v)) / h -
      (2 * x * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)| ≤
      1000 / (max |x| y) ^ 3 := by
  have ⟨_, hY0, hX_le, hY_le, hd_lo, hd_hi, hD_lo, hD_hi, hDd⟩ :=
    dipoleH_shift_bounds hy hr hu0 hu1 hv0 hv1
  have hD1_lo : (max |x| y) ^ 2 / 4 ≤ (x + u + h) ^ 2 + (y + v) ^ 2 := by
    rcases le_total |x| y with h' | h'
    · have hreq : max |x| y = y := max_eq_right h'
      have hY2 : y ^ 2 ≤ (y + v) ^ 2 := by
        calc y ^ 2 = y * y := by ring
          _ ≤ (y + v) * (y + v) := mul_le_mul (by linarith) (by linarith) hy hY0
          _ = (y + v) ^ 2 := by ring
      rw [hreq]; linarith [sq_nonneg (x + u + h), sq_nonneg y]
    · have hr_eq : max |x| y = |x| := max_eq_left h'
      have hXuh : max |x| y / 2 ≤ |x + u + h| := by
        have := abs_add_le (x + (u + h)) (-(u + h))
        simp only [add_neg_cancel_right, abs_neg] at this
        rw [abs_of_nonneg (by linarith : 0 ≤ u + h)] at this
        have heq : x + u + h = x + (u + h) := by ring
        rw [heq]; linarith
      have hX2 : (max |x| y) ^ 2 / 4 ≤ (x + u + h) ^ 2 := by
        rw [← sq_abs (x + u + h)]
        calc (max |x| y) ^ 2 / 4 = (max |x| y / 2) * (max |x| y / 2) := by ring
          _ ≤ |x + u + h| * |x + u + h| := mul_le_mul hXuh hXuh (by positivity) (abs_nonneg _)
          _ = |x + u + h| ^ 2 := by ring
      linarith [sq_nonneg (y + v)]
  have hA := dipoleH_hdiff_partA hr hY0 hX_le hY_le hD_lo hD_hi hD1_lo hh0 hh1
  have hB := dipoleH_hdiff_partB hy hr (le_max_left _ _) (le_max_right _ _)
    hu0 hu1 hv0 hv1 hd_lo hd_hi hD_lo hD_hi hDd
  have hrew : (dipoleH (x + u) (y + v) - dipoleH (x + u + h) (y + v)) / h -
      (2 * x * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2) =
      ((dipoleH (x + u) (y + v) - dipoleH (x + u + h) (y + v)) / h -
        (2 * (x + u) * (y + v)) / (Real.pi * ((x + u) ^ 2 + (y + v) ^ 2) ^ 2)) +
      ((2 * (x + u) * (y + v)) / (Real.pi * ((x + u) ^ 2 + (y + v) ^ 2) ^ 2) -
        (2 * x * y) / (Real.pi * (x ^ 2 + y ^ 2) ^ 2)) := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans ((add_le_add hA hB).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)


/-- The dipole gradient itself changes by O(r⁻³) under a horizontal shift. -/
theorem dipole_shift {x y : ℝ} (hy : 0 ≤ y) (hr : 4 ≤ max |x| y) :
    |((x+1)^2-y^2)/(Real.pi*((x+1)^2+y^2)^2)
      - (x^2-y^2)/(Real.pi*(x^2+y^2)^2)| ≤ 700 / (max |x| y)^3 ∧
    |2*(x+1)*y/(Real.pi*((x+1)^2+y^2)^2)
      - 2*x*y/(Real.pi*(x^2+y^2)^2)| ≤ 650 / (max |x| y)^3 := by
  have ⟨_, _, _, _, lo, hi, lo', hi', dd⟩ :=
    dipoleH_shift_bounds (u:=1) (v:=0) hy hr zero_le_one le_rfl le_rfl zero_le_one
  constructor
  · simpa only [add_zero] using dipoleH_vdiff_partB (u:=1) (v:=0) hy hr
      (le_max_left _ _) (le_max_right _ _) zero_le_one le_rfl le_rfl zero_le_one lo hi lo' hi' dd
  · simpa only [add_zero] using dipoleH_hdiff_partB (u:=1) (v:=0) hy hr
      (le_max_left _ _) (le_max_right _ _) zero_le_one le_rfl le_rfl zero_le_one lo hi lo' hi' dd

end RotorLog
end
#print axioms RotorLog.Ginf_dipole_err_nonneg
#print axioms RotorLog.dipoleH_taylor_err
#print axioms RotorLog.dipoleH_vdiff_err
#print axioms RotorLog.dipoleH_hdiff_err
#print axioms RotorLog.dipole_shift
