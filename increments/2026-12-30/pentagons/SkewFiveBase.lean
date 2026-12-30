import SkewOutCore
import BirkhoffShared
import BiFast

/-! Self-contained 5-copy column library and shared-triangle positivity helpers
for asymmetric two-parallel-side pentagons `Skew.beveled 1 u v` (`0 < u, v < 1`). -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFive
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff
open Normalize

def sx (u v : ℝ) : ℝ := 5 * (1 + fx u v) / 3
def sy (u v : ℝ) : ℝ := 5 * (1 + gy u v) / 3

theorem five_centroid_beveled {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    (5 : ℕ) • centroid (Skew.beveled 1 u v) = xy (sx u v) (sy u v) := by
  have h3 := three_centroid_beveled hu hu1 hv hv1
  ext j
  have hj := congrArg (fun p : E => p j) h3
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hj ⊢
  simp only [PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hj ⊢
  fin_cases j
  · change 5 * centroid (Skew.beveled 1 u v) 0 = 5 * (1 + fx u v) / 3
    change 3 * centroid (Skew.beveled 1 u v) 0 = 1 + fx u v at hj
    linarith only [hj]
  · change 5 * centroid (Skew.beveled 1 u v) 1 = 5 * (1 + gy u v) / 3
    change 3 * centroid (Skew.beveled 1 u v) 1 = 1 + gy u v at hj
    linarith only [hj]

abbrev Slice5 (u v : ℝ) :=
  Dual.slice 5 (Skew.beveled 1 u v) ((5 : ℕ) • centroid (Skew.beveled 1 u v))

lemma sy_gt_one_add_u {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    1 + u < sy u v := by
  have hD := denUV_pos hu hu1 hv hv1
  unfold sy gy
  have hmul : 0 < denUV u v * (2 + 5 * ((v + u ^ 2 * (1 - v)) / denUV u v) - 3 * u) := by
    have heq : denUV u v * (2 + 5 * ((v + u ^ 2 * (1 - v)) / denUV u v) - 3 * u) =
        (2 - u) + 2 * u ^ 2 * (1 - v) + v * (7 - 5 * u) := by
      field_simp [hD.ne']; unfold denUV; ring
    rw [heq]
    have h1 : 0 < 2 - u := by linarith
    have h2 : 0 ≤ 2 * u ^ 2 * (1 - v) := by
      have : 0 < 1 - v := sub_pos.mpr hv1; positivity
    have h3 : 0 < v * (7 - 5 * u) := mul_pos hv (by linarith)
    linarith
  have hpos : 0 < 2 + 5 * ((v + u ^ 2 * (1 - v)) / denUV u v) - 3 * u := by
    nlinarith only [hmul, hD]
  linarith

lemma sy_lt_two_add_u {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hvu : v < u) :
    sy u v < 2 + u := by
  have hv1 : v < 1 := hvu.trans hu1
  have hD := denUV_pos hu hu1 hv hv1
  unfold sy gy
  have hmul : 0 < denUV u v * (1 + 3 * u - 5 * ((v + u ^ 2 * (1 - v)) / denUV u v)) := by
    have heq : denUV u v * (1 + 3 * u - 5 * ((v + u ^ 2 * (1 - v)) / denUV u v)) =
        1 + 4 * (u - v) - 2 * u ^ 2 * (1 - v) + 2 * u * v := by
      field_simp [hD.ne']; unfold denUV; ring
    rw [heq]
    have hpos1 : 0 < 1 - 2 * u ^ 2 * (1 - u) := by
      have hid : 1 - 2 * u ^ 2 * (1 - u) = (1 - u) ^ 2 * (1 + 2 * u) + u ^ 2 := by ring
      rw [hid]; positivity
    have hpos2 : 0 < (4 - 2 * u ^ 2) * (u - v) :=
      mul_pos (by nlinarith only [hu, hu1]) (sub_pos.mpr hvu)
    have hsplit : 1 + 4 * (u - v) - 2 * u ^ 2 * (1 - v) + 2 * u * v =
        (1 - 2 * u ^ 2 * (1 - u)) + (4 - 2 * u ^ 2) * (u - v) + 2 * u * v := by ring
    rw [hsplit]
    linarith only [hpos1, hpos2, mul_pos hu hv]
  have hpos : 0 < 1 + 3 * u - 5 * ((v + u ^ 2 * (1 - v)) / denUV u v) := by
    nlinarith only [hmul, hD]
  linarith

lemma sx_lt_three {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    sx u v < 3 := by
  have hD := denUV_pos hu hu1 hv hv1
  unfold sx fx
  have hmul : 0 < denUV u v * (4 - 5 * ((u + v ^ 2 * (1 - u)) / denUV u v)) := by
    have heq : denUV u v * (4 - 5 * ((u + v ^ 2 * (1 - u)) / denUV u v)) =
        (4 - u) + v * (1 - u) * (4 - 5 * v) := by
      field_simp [hD.ne']; unfold denUV; ring
    rw [heq]
    have h1 : 3 < 4 - u := by linarith
    have h2 : -1 ≤ v * (1 - u) * (4 - 5 * v) := by
      have : -1 ≤ v * (4 - 5 * v) := by nlinarith only [hv, hv1]
      nlinarith only [this, hu, hu1]
    linarith
  have hpos : 0 < 4 - 5 * ((u + v ^ 2 * (1 - u)) / denUV u v) := by nlinarith only [hmul, hD]
  linarith

lemma gy_lt_fx {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hvu : v < u) :
    gy u v < fx u v := by
  have hv1 : v < 1 := hvu.trans hu1
  have hD := denUV_pos hu hu1 hv hv1
  unfold fx gy
  have hsub : 0 < (u + v ^ 2 * (1 - u)) - (v + u ^ 2 * (1 - v)) := by
    have : (u + v ^ 2 * (1 - u)) - (v + u ^ 2 * (1 - v)) =
        (u - v) * (1 - u - v + u * v) := by ring
    rw [this]
    exact mul_pos (sub_pos.mpr hvu) (by nlinarith only [hu1, hv1, mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hv1)])
  exact div_lt_div_of_pos_right (by linarith) hD

lemma bevel_qD {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < 1 - u * v - (1 - u) * (sx u v - 2) - (1 - v) * (sy u v - 1 - u) := by
  have hD := denUV_pos hu hu1 hv hv1
  let a := 1 - u
  let b := 1 - v
  have ha : 0 < a := sub_pos.mpr hu1
  have hb : 0 < b := sub_pos.mpr hv1
  have ha1 : 0 < 1 - a := by dsimp [a]; linarith
  have hb1 : 0 < 1 - b := by dsimp [b]; linarith
  have hmul : denUV u v * (3 * (1 - u * v - (1 - u) * (sx u v - 2) -
      (1 - v) * (sy u v - 1 - u))) =
      3 * a * (1 - b) ^ 2 + 3 * b * (1 - a) ^ 2 +
        a * b * (3 * a * (1 - b) + 3 * b * (1 - a) + 2 * a * b) := by
    unfold sx sy fx gy
    field_simp [hD.ne']
    dsimp [a, b]
    unfold denUV
    ring
  have hrhs : 0 < 3 * a * (1 - b) ^ 2 + 3 * b * (1 - a) ^ 2 +
      a * b * (3 * a * (1 - b) + 3 * b * (1 - a) + 2 * a * b) := by
    positivity
  nlinarith only [hmul, hrhs, hD]

lemma bevel_qE {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < 1 - u * v - (1 - u) * (sx u v - 2 - v) - (1 - v) * (sy u v - 1 - u) := by
  have hD := bevel_qD hu hu1 hv hv1
  have hv1u : 0 < (1 - u) * v := mul_pos (sub_pos.mpr hu1) hv
  linarith

/-- Column `ABCE`: `O, B, C, E, qD`. -/
theorem col_ABCE {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hx0 : 2 ≤ sx u v) (hx1 : sx u v ≤ 3)
    (hy0 : 1 + u ≤ sy u v) (hy1 : sy u v ≤ 2 + u)
    (hb : 0 ≤ 1 - u * v - (1 - u) * (sx u v - 2) - (1 - v) * (sy u v - 1 - u)) :
    ![O, B 1, C 1 u, E₀ 1, xy (sx u v - 2) (sy u v - 1 - u)] ∈ Slice5 u v := by
  have hsz := bevel_size hu hu1 hv hv1
  have hk := hsz.order.cycle
  have hq : xy (sx u v - 2) (sy u v - 1 - u) ∈ Skew.beveled 1 u v :=
    hsz.mem (by change 0 ≤ sx u v - 2; linarith)
      (by change 0 ≤ sy u v - 1 - u; linarith)
      (by change sx u v - 2 ≤ 1; linarith)
      (by change sy u v - 1 - u ≤ 1; linarith)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * (sx u v - 2) - (1 - v) * (sy u v - 1 - u); linarith)
  apply mk_slice5 hk.mem hk.next.mem hk.next.next.mem hk.next.next.next.next.mem hq
  rw [five_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j
  · simp [O, B, C, E₀, xy, PiLp.add_apply]; ring
  · simp [O, B, C, E₀, xy, PiLp.add_apply]; ring

/-- Column `ABCD`: `O, B, C, D, qE`. -/
theorem col_ABCD {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hx0 : 2 + v ≤ sx u v) (hx1 : sx u v ≤ 3 + v)
    (hy0 : 1 + u ≤ sy u v) (hy1 : sy u v ≤ 2 + u)
    (hb : 0 ≤ 1 - u * v - (1 - u) * (sx u v - 2 - v) - (1 - v) * (sy u v - 1 - u)) :
    ![O, B 1, C 1 u, D 1 v, xy (sx u v - 2 - v) (sy u v - 1 - u)] ∈ Slice5 u v := by
  have hsz := bevel_size hu hu1 hv hv1
  have hk := hsz.order.cycle
  have hq : xy (sx u v - 2 - v) (sy u v - 1 - u) ∈ Skew.beveled 1 u v :=
    hsz.mem (by change 0 ≤ sx u v - 2 - v; linarith)
      (by change 0 ≤ sy u v - 1 - u; linarith)
      (by change sx u v - 2 - v ≤ 1; linarith)
      (by change sy u v - 1 - u ≤ 1; linarith)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * (sx u v - 2 - v) - (1 - v) * (sy u v - 1 - u); linarith)
  apply mk_slice5 hk.mem hk.next.mem hk.next.next.mem hk.next.next.next.mem hq
  rw [five_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j
  · simp [O, B, C, D, xy, PiLp.add_apply]; ring
  · simp [O, B, C, D, xy, PiLp.add_apply]; ring

/-- Column `OCD_axis` (`X_A2`): `O, C, D, (sx-1-v, 0), (0, sy-1-u)`. -/
theorem col_OCD_axis {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hx0 : 1 + v ≤ sx u v) (hx1 : sx u v ≤ 2 + v)
    (hy0 : 1 + u ≤ sy u v) (hy1 : sy u v ≤ 2 + u) :
    ![O, C 1 u, D 1 v, xy (sx u v - 1 - v) 0, xy 0 (sy u v - 1 - u)] ∈ Slice5 u v := by
  have hsz := bevel_size hu hu1 hv hv1
  have hk := hsz.order.cycle
  have h1 : xy (sx u v - 1 - v) 0 ∈ Skew.beveled 1 u v :=
    hsz.mem (by change 0 ≤ sx u v - 1 - v; linarith) le_rfl
      (by change sx u v - 1 - v ≤ 1; linarith) (by change (0 : ℝ) ≤ 1; norm_num)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * (sx u v - 1 - v) - (1 - v) * 0
          nlinarith only [hx1, hu, hu1, hv, hv1])
  have h2 : xy 0 (sy u v - 1 - u) ∈ Skew.beveled 1 u v :=
    hsz.mem le_rfl (by change 0 ≤ sy u v - 1 - u; linarith)
      (by change (0 : ℝ) ≤ 1; norm_num) (by change sy u v - 1 - u ≤ 1; linarith)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * 0 - (1 - v) * (sy u v - 1 - u)
          nlinarith only [hy1, hu, hu1, hv, hv1])
  apply mk_slice5 hk.mem hk.next.next.mem hk.next.next.next.mem h1 h2
  rw [five_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j
  · simp [O, C, D, xy, PiLp.add_apply]
  · simp [O, C, D, xy, PiLp.add_apply]; ring

/-- Column `OBD_axis` (`X_AX`): `O, B, D, (sx-1-v, 0), (0, sy-1)`. -/
theorem col_OBD_axis {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hx0 : 1 + v ≤ sx u v) (hx1 : sx u v ≤ 2 + v)
    (hy0 : 1 ≤ sy u v) (hy1 : sy u v ≤ 2) :
    ![O, B 1, D 1 v, xy (sx u v - 1 - v) 0, xy 0 (sy u v - 1)] ∈ Slice5 u v := by
  have hsz := bevel_size hu hu1 hv hv1
  have hk := hsz.order.cycle
  have h1 : xy (sx u v - 1 - v) 0 ∈ Skew.beveled 1 u v :=
    hsz.mem (by change 0 ≤ sx u v - 1 - v; linarith) le_rfl
      (by change sx u v - 1 - v ≤ 1; linarith) (by change (0 : ℝ) ≤ 1; norm_num)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * (sx u v - 1 - v) - (1 - v) * 0
          nlinarith only [hx1, hu, hu1, hv, hv1])
  have h2 : xy 0 (sy u v - 1) ∈ Skew.beveled 1 u v :=
    hsz.mem le_rfl (by change 0 ≤ sy u v - 1; linarith)
      (by change (0 : ℝ) ≤ 1; norm_num) (by change sy u v - 1 ≤ 1; linarith)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * 0 - (1 - v) * (sy u v - 1)
          nlinarith only [hy1, hu, hu1, hv, hv1])
  apply mk_slice5 hk.mem hk.next.mem hk.next.next.next.mem h1 h2
  rw [five_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j
  · simp [O, B, D, xy, PiLp.add_apply]
  · simp [O, B, D, xy, PiLp.add_apply]

/-- Column `OCE_axis` (`Y_AX`): `O, C, E, (sx-1, 0), (0, sy-1-u)`. -/
theorem col_OCE_axis {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hx0 : 1 ≤ sx u v) (hx1 : sx u v ≤ 2)
    (hy0 : 1 + u ≤ sy u v) (hy1 : sy u v ≤ 2 + u) :
    ![O, C 1 u, E₀ 1, xy (sx u v - 1) 0, xy 0 (sy u v - 1 - u)] ∈ Slice5 u v := by
  have hsz := bevel_size hu hu1 hv hv1
  have hk := hsz.order.cycle
  have h1 : xy (sx u v - 1) 0 ∈ Skew.beveled 1 u v :=
    hsz.mem (by change 0 ≤ sx u v - 1; linarith) le_rfl
      (by change sx u v - 1 ≤ 1; linarith) (by change (0 : ℝ) ≤ 1; norm_num)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * (sx u v - 1) - (1 - v) * 0
          nlinarith only [hx1, hu, hu1, hv, hv1])
  have h2 : xy 0 (sy u v - 1 - u) ∈ Skew.beveled 1 u v :=
    hsz.mem le_rfl (by change 0 ≤ sy u v - 1 - u; linarith)
      (by change (0 : ℝ) ≤ 1; norm_num) (by change sy u v - 1 - u ≤ 1; linarith)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * 0 - (1 - v) * (sy u v - 1 - u)
          nlinarith only [hy1, hu, hu1, hv, hv1])
  apply mk_slice5 hk.mem hk.next.next.mem hk.next.next.next.next.mem h1 h2
  rw [five_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j
  · simp [O, C, E₀, xy, PiLp.add_apply]
  · simp [O, C, E₀, xy, PiLp.add_apply]; ring

/-- Region `AC`: `{ABCE, ABCD}` valid whenever `0 < v < u < 1` and `2 + v ≤ sx u v`. -/
theorem AC_valid {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hvu : v < u)
    (hlo : 2 + v ≤ sx u v) :
    (![O, B 1, C 1 u, E₀ 1, xy (sx u v - 2) (sy u v - 1 - u)] ∈ Slice5 u v) ∧
    (![O, B 1, C 1 u, D 1 v, xy (sx u v - 2 - v) (sy u v - 1 - u)] ∈ Slice5 u v) := by
  have hv1 : v < 1 := hvu.trans hu1
  have hsy_gt := sy_gt_one_add_u hu hu1 hv hv1
  have hsy_lt := sy_lt_two_add_u hu hu1 hv hvu
  have hsx_lt := sx_lt_three hu hu1 hv hv1
  exact ⟨col_ABCE hu hu1 hv hv1 (by linarith) hsx_lt.le hsy_gt.le hsy_lt.le
      (bevel_qD hu hu1 hv hv1).le,
    col_ABCD hu hu1 hv hv1 hlo (by linarith) hsy_gt.le hsy_lt.le
      (bevel_qE hu hu1 hv hv1).le⟩

/-- Region `A2_ABCE`: `{X_A2, ABCE}` valid whenever `0 < v < u < 1` and `2 ≤ sx u v ≤ 2 + v`. -/
theorem A2_ABCE_valid {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hvu : v < u)
    (hlo : 2 ≤ sx u v) (hhi : sx u v ≤ 2 + v) :
    (![O, C 1 u, D 1 v, xy (sx u v - 1 - v) 0, xy 0 (sy u v - 1 - u)] ∈ Slice5 u v) ∧
    (![O, B 1, C 1 u, E₀ 1, xy (sx u v - 2) (sy u v - 1 - u)] ∈ Slice5 u v) := by
  have hv1 : v < 1 := hvu.trans hu1
  have hsy_gt := sy_gt_one_add_u hu hu1 hv hv1
  have hsy_lt := sy_lt_two_add_u hu hu1 hv hvu
  have hsx_lt := sx_lt_three hu hu1 hv hv1
  exact ⟨col_OCD_axis hu hu1 hv hv1 (by linarith) hhi hsy_gt.le hsy_lt.le,
    col_ABCE hu hu1 hv hv1 hlo hsx_lt.le hsy_gt.le hsy_lt.le (bevel_qD hu hu1 hv hv1).le⟩

/-- Region `AX`: `{X_AX, Y_AX}` valid whenever `0 < v < u < 1` and `sx u v ≤ 2`. -/
theorem AX_valid {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hvu : v < u)
    (hsx : sx u v ≤ 2) :
    (![O, B 1, D 1 v, xy (sx u v - 1 - v) 0, xy 0 (sy u v - 1)] ∈ Slice5 u v) ∧
    (![O, C 1 u, E₀ 1, xy (sx u v - 1) 0, xy 0 (sy u v - 1 - u)] ∈ Slice5 u v) := by
  have hv1 : v < 1 := hvu.trans hu1
  have hfx_le : fx u v ≤ 1 / 5 := by unfold sx at hsx; linarith
  have hgy_lt : gy u v < fx u v := gy_lt_fx hu hu1 hv hvu
  have hgy_pos : 0 < gy u v := (gy_bounds hu hu1 hv hv1).1
  have hfx_pos : 0 < fx u v := (fx_bounds hu hu1 hv hv1).1
  have hsy_le : sy u v ≤ 2 := by unfold sy; linarith
  have hsy_gt : 1 + u < sy u v := sy_gt_one_add_u hu hu1 hv hv1
  have hsy_lt : sy u v < 2 + u := sy_lt_two_add_u hu hu1 hv hvu
  have hv_lt : v < 2 / 3 := by
    have hD := denUV_pos hu hu1 hv hv1
    by_contra! hge
    have : u > 2 / 3 := lt_of_le_of_lt hge hvu
    have hfx_lb : 1 / 5 < fx u v := by
      unfold fx
      rw [lt_div_iff₀ hD]
      unfold denUV
      nlinarith only [hu1, hv, hv1, hge, this, mul_pos (sub_pos.mpr hu1) (sq_pos_of_pos hv)]
    linarith
  have hsx_ge_1v : 1 + v ≤ sx u v := by unfold sx; linarith
  have hsx_ge_1 : 1 ≤ sx u v := by unfold sx; linarith
  exact ⟨col_OBD_axis hu hu1 hv hv1 hsx_ge_1v (by linarith) (by linarith) hsy_le,
    col_OCE_axis hu hu1 hv hv1 hsx_ge_1 hsx hsy_gt.le hsy_lt.le⟩

/-- Reusable positivity helper on the open positive quadrant `x > 0, y > 0`:
any `nn`-certified `Bi.Poly` with at least one strictly positive coefficient
evaluates to a strictly positive real number. -/
def anyPosVec (u : Vec) : Bool := u.any (fun k => decide (0 < k))
def anyPos (p : Poly) : Bool := p.any anyPosVec

lemma atR_nonneg_of_good {y : ℝ} (hy : 0 ≤ y) : ∀ v : Vec, good v = true → 0 ≤ atR y v
  | [], _ => by simp [atR]
  | a :: rest, h => by
    simp only [good, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [atR]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    have hr : 0 ≤ atR y rest := atR_nonneg_of_good hy rest h.2
    nlinarith

lemma atR_pos_of_anyPos {y : ℝ} (hy : 0 < y) : ∀ v : Vec,
    good v = true → anyPosVec v = true → 0 < atR y v
  | [], _, h => by simp [anyPosVec] at h
  | a :: rest, hnn, hpos => by
    simp only [good, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnn
    simp only [anyPosVec, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hpos
    rw [atR]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnn.1
    have hr : 0 ≤ atR y rest := atR_nonneg_of_good hy.le rest hnn.2
    rcases hpos with hap | hrest
    · have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hap
      nlinarith
    · have hr' : 0 < atR y rest := atR_pos_of_anyPos hy rest hnn.2 hrest
      nlinarith

lemma val_pos_of_anyPos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ∀ p : Poly,
    nn p = true → anyPos p = true → 0 < val x y p
  | [], _, h => by simp [anyPos] at h
  | u :: rest, hnn, hpos => by
    simp only [nn, List.all_cons, Bool.and_eq_true] at hnn
    simp only [anyPos, List.any_cons, Bool.or_eq_true] at hpos
    rw [val]
    have hu_nn : 0 ≤ atR y u := atR_nonneg_of_good hy.le u hnn.1
    have hr_nn : 0 ≤ val x y rest := Bi.nonneg rest hnn.2 hx.le hy.le
    rcases hpos with hu | hrest
    · have hu' : 0 < atR y u := atR_pos_of_anyPos hy u hnn.1 hu
      nlinarith
    · have hr' : 0 < val x y rest := val_pos_of_anyPos hx hy rest hnn.2 hrest
      nlinarith

def scalePoly (k : ℤ) (p : Poly) : Poly := p.map (scale k)

lemma val_scalePoly (x y : ℝ) (k : ℤ) (p : Poly) :
    val x y (scalePoly k p) = (k : ℝ) * val x y p :=
  BiFast.val_map_scale x y k p

def negPoly (p : Poly) : Poly := scalePoly (-1) p

lemma val_negPoly (x y : ℝ) (p : Poly) : val x y (negPoly p) = -val x y p := by
  unfold negPoly
  rw [val_scalePoly]; norm_num

end PentMix.Table.Param.SkewFive
