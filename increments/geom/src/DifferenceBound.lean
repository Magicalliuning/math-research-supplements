import DifferenceVolume
import CentralUnion

noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d n m : ℕ} {K : Set (V d)}

lemma central_difference (hk : IsConvexBody K) (hd : 0 < d) {x y : V d}
    (hx : x ∈ K) (hy : y ∈ K) :
    center K + ((d:ℝ)+1)⁻¹ • (x-y) ∈ K := by
  let r := ((d:ℝ)+1)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r + r*d = 1 := by
    calc
      r + r*d = r * ((d:ℝ)+1) := by ring
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have he : r • x + (r*d) • (center K + (d:ℝ)⁻¹ • (center K - y)) =
      center K + r • (x-y) := by
    rw [smul_add,smul_smul,mul_assoc r, mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0),mul_one,
      smul_sub,smul_sub,show r*d = 1-r by linarith,sub_smul,one_smul]
    abel
  change center K + r • (x-y) ∈ K
  rw [← he]
  exact hk.2.1 hx (centroid_reflection hk hd hy) hr (mul_nonneg hr (Nat.cast_nonneg _)) hr'

theorem difference_fraction (hk : IsConvexBody K) (hd : 0 < d) :
    (2:ℝ)^d * volume.real K ≤ ((d:ℝ)+1)^d * volume.real (centralPart K) := by
  let r := (d:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  let a := -(r • center K)
  let T := fun x => a + r • x
  have hs : K - K ⊆ T '' centralPart K := by
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
    refine ⟨center K + r⁻¹ • (x-y),⟨central_difference hk hd hx hy,?_⟩,?_⟩
    · change center K + center K - (center K + r⁻¹ • (x-y)) ∈ K
      have he : center K + center K - (center K + r⁻¹ • (x-y)) =
          center K + r⁻¹ • (y-x) := by simp only [smul_sub]; abel
      rw [he]
      exact central_difference hk hd hy hx
    · unfold T a
      rw [smul_add,smul_inv_smul₀ hr.ne',neg_add_cancel_left]
  have hC : IsCompact (centralPart K) := lens_compact hk.1 _
  have h := measureReal_mono (μ := volume) hs
    (hC.image (show Continuous T by unfold T; fun_prop)).measure_lt_top.ne
  refine (difference_volume hd hk.1 hk.2.1).trans (h.trans_eq ?_)
  unfold T
  rw [Measure.real,SimplexCone.scaled_volume _ _ hr.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

theorem difference_count (hk : IsConvexBody K) (hd : 0 < d) (hm : Even m) (hr : d ≤ m)
    (hn : m ≤ n) (hb : (m:ℝ) * ((d:ℝ)+1)^d ≤ (n:ℝ) * (1-(d:ℝ)/m)^d * 2^d) :
    Exact n K := by
  apply sufficient_count hk hd hm hr hn
  have h1 := mul_le_mul_of_nonneg_left (difference_fraction hk hd) (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_right hb (measureReal_nonneg (μ := volume) (s := centralPart K))
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^d)).mp
  linarith only [h1,h2]

theorem plane_31 (K : Set (V 2)) (hk : IsConvexBody K) (n : ℕ) (hn : 31 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  apply (exact_iff _ hk n).mp
  apply difference_count hk (by decide) (m := 6) (by decide) (by decide) (by omega)
  have hh : (31:ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

theorem space_228 (K : Set (V 3)) (hk : IsConvexBody K) (n : ℕ) (hn : 228 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  apply (exact_iff _ hk n).mp
  apply difference_count hk (by decide) (m := 12) (by decide) (by decide) (by omega)
  have hh : (228:ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

theorem four_1908 (K : Set (V 4)) (hk : IsConvexBody K) (n : ℕ) (hn : 1908 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  apply (exact_iff _ hk n).mp
  apply difference_count hk (by decide) (m := 20) (by decide) (by decide) (by omega)
  have hh : (1908:ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

end Wang
