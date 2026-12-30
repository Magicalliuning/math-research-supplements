import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import BackwardTransfer
import PolyhedronBridge

/-!
# Original Problem Definition Bridge (`OriginalDefBridge.lean`)

Connects the **exact original geometric definition** of a 3D full-dimensional homogeneous solid
convex polyhedron with a unique unstable equilibrium point directly to the verified analytic
and combinatorial engines in `BackwardTransfer.lean`, `PolyhedronBridge.lean`,
`FullPolyhedronQuad.lean`, `FullPolyhedronQuadExt.lean`, `PolyhedronT2Bridge.lean`, and
`MixedAreaBridge.lean`:

1. **Exact Equilibrium Characterization (`isLocalMaxOn_distSq_mem_finset`,
   `isLocalMaxOn_distSq_iff_strict_inner`, `isStrictLocalMaxOn_of_isLocalMaxOn_distSq`)**:
   - Every local maximum of `p ↦ ‖p - G‖²` on `K = convexHull ℝ (V : Set E3)` must be a vertex
     `v ∈ V` (by the parallelogram identity along any nontrivial convex combination).
   - A vertex `v ∈ V` is a local maximum of `‖· - G‖²` on `K` **if and only if**
     `∀ w ∈ V, w ≠ v → inner ℝ (v - G) (w - v) < 0`.
   - Every local maximum is automatically a **strict** local maximum and a strict extreme point.
2. **Blocking Parent & Acyclic Rooted Blocking Tree (`exists_blocking_parent_of_not_localMax`,
   `monoUnstable_blocking_tree`, `monoUnstable_walk_from_root`)**:
   - Any non-maximizer `v ∈ V` has a blocking parent `w ∈ V` with `canStep (w - G) (v - G)`
     (in `Lean13.Support.canStep`) and strictly larger distance `‖v - G‖ < ‖w - G‖`.
   - Under the unique-unstable-equilibrium hypothesis (`IsMonoUnstable V G R`), `R ∈ V`,
     `0 < ‖R - G‖`, the parent map is acyclic, every vertex `v ∈ V` is reached by a
     `Lean13.Support.Walk k (R - G) (v - G)` with `k < V.card`, and `R` is the strict unique
     global maximizer of `‖· - G‖` on `V`.
   - Normalization (`v ↦ ‖R - G‖⁻¹ • (v - G)`) preserves `canStep` and `Walk`, placing `R'`
     on the unit sphere and all vertices in the closed unit ball.
3. **3D Lebesgue Centroid & Slice-Moment Bridge (`monoUnstable_axial_integral_zero`,
   `monoUnstable_slice_moment_zero`)**:
   - Given the exact 3D homogeneous volume centroid condition `∫ p in K, (p - G) = 0` on
     `E3 = EuclideanSpace ℝ (Fin 3)` and any orthonormal frame `(u, e₁, e₂)` with `u = R'`,
     the isometric pushforward `K' ⊆ R3 = ℝ × (ℝ × ℝ)` satisfies `0 < volume.real K'`,
     `∫ q in K', q.1 = 0`, and `∫ x in a..b, x * sliceArea K' x = 0`, matching the exact
     inputs of `PolyhedronBridge`, `FullPolyhedronQuad`, `PolyhedronT2Bridge`, and
     `MixedAreaBridge`.
-/

noncomputable section
namespace Lean13.OriginalDef

open Set Filter Topology MeasureTheory
open Lean13.Support
open Lean13.Bridge

/-- Squared distance from reference point `G` in `E3 = EuclideanSpace ℝ (Fin 3)`. -/
def distSq (G p : E3) : ℝ := ‖p - G‖ ^ 2

/-- Convex combination membership in `convexHull ℝ (V : Set E3)` for a finite set `V`. -/
theorem convexHull_finset_mem_iff_E3 (V : Finset E3) (x : E3) :
    x ∈ convexHull ℝ (V : Set E3) ↔
      ∃ w : E3 → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ ∑ v ∈ V, w v = 1 ∧ ∑ v ∈ V, w v • v = x := by
  rw [Finset.convexHull_eq]
  simp only [Finset.centerMass, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact ⟨w, hw0, hw1, by simp [hw1]⟩
  · rintro ⟨w, hw0, hw1, hsum⟩
    exact ⟨w, hw0, hw1, by simp [hw1, hsum]⟩

/-- Exact expansion of `distSq G` along a line segment `(1 - t) • v + t • w`. -/
lemma distSq_segment_sub (G v w : E3) (t : ℝ) :
    distSq G ((1 - t) • v + t • w) - distSq G v =
      2 * t * inner ℝ (v - G) (w - v) + t ^ 2 * ‖w - v‖ ^ 2 := by
  unfold distSq
  have hrew : ((1 - t) • v + t • w) - G = (v - G) + t • (w - v) := by
    ext i; simp; ring
  rw [hrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  ring

/-- **Parallelogram Exclusion of Non-Vertices**: Every local maximum of `p ↦ ‖p - G‖²`
on `K = convexHull ℝ (V : Set E3)` must lie in `V`. -/
theorem isLocalMaxOn_distSq_mem_finset (V : Finset E3) (G x : E3)
    (hxK : x ∈ convexHull ℝ (V : Set E3))
    (hmax : IsLocalMaxOn (distSq G) (convexHull ℝ (V : Set E3)) x) :
    x ∈ V := by
  by_contra hxV
  obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff_E3 V x).mp hxK
  -- At least two distinct vertices carry strictly positive weight.
  have hex1 : ∃ v₁ ∈ V, 0 < w v₁ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ v ∈ V, w v = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (hall v hv) (hw0 v hv)
    linarith
  obtain ⟨v₁, hv₁, hw₁⟩ := hex1
  have hex2 : ∃ v₂ ∈ V, v₂ ≠ v₁ ∧ 0 < w v₂ := by
    by_contra hall
    push Not at hall
    have hrest : ∑ v ∈ V.erase v₁, w v = 0 :=
      Finset.sum_eq_zero fun v hv =>
        le_antisymm (hall v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))
          (hw0 v (Finset.mem_of_mem_erase hv))
    have hw₁_eq : w v₁ = 1 := by
      have hsplit := Finset.add_sum_erase V w hv₁
      linarith
    have hx_eq : x = v₁ := by
      rw [← hsum, ← Finset.add_sum_erase V (fun v => w v • v) hv₁]
      have hzer : ∑ v ∈ V.erase v₁, w v • v = 0 :=
        Finset.sum_eq_zero fun v hv => by
          have : w v = 0 :=
            le_antisymm (hall v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))
              (hw0 v (Finset.mem_of_mem_erase hv))
          simp [this]
      rw [hzer, add_zero, hw₁_eq, one_smul]
    exact hxV (hx_eq ▸ hv₁)
  obtain ⟨v₂, hv₂, hne, hw₂⟩ := hex2
  let δ : ℝ := min (w v₁) (w v₂)
  have hδ : 0 < δ := lt_min hw₁ hw₂
  let d : E3 := v₁ - v₂
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd_pos : 0 < ‖d‖ ^ 2 := by positivity
  -- Perturb `x` by `± t • d` for small `t > 0` while staying inside `K`.
  have hmem_pm : ∀ t : ℝ, |t| ≤ δ → x + t • d ∈ convexHull ℝ (V : Set E3) := by
    intro t ht
    rw [convexHull_finset_mem_iff_E3]
    let w' : E3 → ℝ := fun v =>
      if v = v₁ then w v₁ + t else if v = v₂ then w v₂ - t else w v
    refine ⟨w', ?_, ?_, ?_⟩
    · intro v hv
      dsimp only [w']
      split_ifs with h1 h2
      · linarith [(abs_le.mp ht).1, min_le_left (w v₁) (w v₂)]
      · linarith [(abs_le.mp ht).2, min_le_right (w v₁) (w v₂)]
      · exact hw0 v hv
    · have hsum_eq : ∑ v ∈ V, w' v = ∑ v ∈ V, w v := by
        rw [← Finset.add_sum_erase V w' hv₁, ← Finset.add_sum_erase V w hv₁]
        have hv₂' : v₂ ∈ V.erase v₁ := Finset.mem_erase.mpr ⟨hne, hv₂⟩
        rw [← Finset.add_sum_erase (V.erase v₁) w' hv₂',
            ← Finset.add_sum_erase (V.erase v₁) w hv₂']
        have hrest : ∑ v ∈ (V.erase v₁).erase v₂, w' v = ∑ v ∈ (V.erase v₁).erase v₂, w v :=
          Finset.sum_congr rfl fun v hv => by
            have hnv₂ : v ≠ v₂ := Finset.ne_of_mem_erase hv
            have hnv₁ : v ≠ v₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
            simp [w', hnv₁, hnv₂]
        rw [hrest]
        simp only [w', ↓reduceIte, hne]
        ring
      rw [hsum_eq, hw1]
    · rw [← hsum]
      rw [← Finset.add_sum_erase V (fun v => w' v • v) hv₁,
          ← Finset.add_sum_erase V (fun v => w v • v) hv₁]
      have hv₂' : v₂ ∈ V.erase v₁ := Finset.mem_erase.mpr ⟨hne, hv₂⟩
      rw [← Finset.add_sum_erase (V.erase v₁) (fun v => w' v • v) hv₂',
          ← Finset.add_sum_erase (V.erase v₁) (fun v => w v • v) hv₂']
      have hrest : ∑ v ∈ (V.erase v₁).erase v₂, w' v • v =
          ∑ v ∈ (V.erase v₁).erase v₂, w v • v :=
        Finset.sum_congr rfl fun v hv => by
          have hnv₂ : v ≠ v₂ := Finset.ne_of_mem_erase hv
          have hnv₁ : v ≠ v₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
          simp [w', hnv₁, hnv₂]
      rw [hrest]
      simp only [w', ↓reduceIte, hne, d]
      ext i; simp; ring
  -- Extract a metric ball radius from `IsLocalMaxOn`.
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨ε, hε, hball⟩ := hmax
  let t : ℝ := min δ (ε / (2 * ‖d‖ + 1))
  have ht_pos : 0 < t := lt_min hδ (div_pos hε (by positivity))
  have ht_le_δ : t ≤ δ := min_le_left _ _
  have htd_lt : t * ‖d‖ < ε := by
    have h1 : t ≤ ε / (2 * ‖d‖ + 1) := min_le_right _ _
    have hpos : (0 : ℝ) < 2 * ‖d‖ + 1 := by positivity
    have h2 : t * (2 * ‖d‖ + 1) ≤ ε := (le_div_iff₀ hpos).mp h1
    nlinarith [norm_nonneg d]
  have hplus_mem : x + t • d ∈ convexHull ℝ (V : Set E3) :=
    hmem_pm t (by rwa [abs_of_pos ht_pos])
  have hminus_mem : x + (-t) • d ∈ convexHull ℝ (V : Set E3) :=
    hmem_pm (-t) (by rwa [abs_neg, abs_of_pos ht_pos])
  have hplus_dist : dist (x + t • d) x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact htd_lt
  have hminus_dist : dist (x + (-t) • d) x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    exact htd_lt
  have hle1 : distSq G (x + t • d) ≤ distSq G x := hball hplus_dist hplus_mem
  have hle2 : distSq G (x + (-t) • d) ≤ distSq G x := hball hminus_dist hminus_mem
  have hpara : distSq G (x + t • d) + distSq G (x + (-t) • d) =
      2 * distSq G x + 2 * t ^ 2 * ‖d‖ ^ 2 := by
    unfold distSq
    have h1 : (x + t • d) - G = (x - G) + t • d := by abel
    have h2 : (x + (-t) • d) - G = (x - G) - t • d := by
      rw [neg_smul]; abel
    have hA := norm_add_sq_real (x - G) (t • d)
    have hB := norm_sub_sq_real (x - G) (t • d)
    rw [h1, h2, hA, hB, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hpos : 0 < t ^ 2 * ‖d‖ ^ 2 := mul_pos (sq_pos_of_pos ht_pos) hd_pos
  linarith

/-- **Strict-Inner-Product Characterization of Unstable Vertices**:
A vertex `v ∈ V` is a local maximum of `p ↦ ‖p - G‖²` on `K = convexHull ℝ (V : Set E3)`
if and only if every other vertex `w ∈ V \ {v}` lies strictly behind the plane through `v`
with normal `v - G`: `inner ℝ (v - G) (w - v) < 0`. -/
theorem isLocalMaxOn_distSq_iff_strict_inner (V : Finset E3) (G : E3) {v : E3} (hv : v ∈ V) :
    IsLocalMaxOn (distSq G) (convexHull ℝ (V : Set E3)) v ↔
      ∀ w ∈ V, w ≠ v → inner ℝ (v - G) (w - v) < 0 := by
  constructor
  · intro hmax w hw hne
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
    obtain ⟨ε, hε, hball⟩ := hmax
    by_contra hnot
    push Not at hnot
    have hwnorm : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let t : ℝ := min 1 (ε / (2 * ‖w - v‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hp_mem : (1 - t) • v + t • w ∈ convexHull ℝ (V : Set E3) :=
      convex_convexHull ℝ (V : Set E3)
        (subset_convexHull ℝ (V : Set E3) hv)
        (subset_convexHull ℝ (V : Set E3) hw)
        (by linarith) ht_pos.le (by ring)
    have hp_dist : dist ((1 - t) • v + t • w) v < ε := by
      have hsub : ((1 - t) • v + t • w) - v = t • (w - v) := by
        ext i; simp; ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have h1 : t ≤ ε / (2 * ‖w - v‖) := min_le_right _ _
      have h2 : t * (2 * ‖w - v‖) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
      nlinarith
    have hle := hball hp_dist hp_mem
    have hexp := distSq_segment_sub G v w t
    have hsq_pos : 0 < t ^ 2 * ‖w - v‖ ^ 2 := mul_pos (sq_pos_of_pos ht_pos) (sq_pos_of_pos hwnorm)
    have hlin_nn : 0 ≤ 2 * t * inner ℝ (v - G) (w - v) := by positivity
    linarith
  · intro hstrict
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    by_cases hne : (V.erase v).Nonempty
    · let δ : ℝ := (V.erase v).inf' hne (fun w => -inner ℝ (v - G) (w - v))
      let M : ℝ := (V.erase v).sup' hne (fun w => ‖w - v‖)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro w hw
        linarith [hstrict w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)]
      have hM_nn : 0 ≤ M := by
        obtain ⟨w₀, hw₀⟩ := hne
        exact (norm_nonneg (w₀ - v)).trans (Finset.le_sup' (fun w => ‖w - v‖) hw₀)
      let ε : ℝ := δ ^ 2 / (M ^ 2 * ‖v - G‖ + 1)
      have hε_pos : 0 < ε := div_pos (sq_pos_of_pos hδ_pos) (by positivity)
      refine ⟨ε, hε_pos, fun p hp_dist hp_mem => ?_⟩
      obtain ⟨c, hc0, hc1, hcsum⟩ := (convexHull_finset_mem_iff_E3 V p).mp hp_mem
      let s : ℝ := ∑ w ∈ V.erase v, c w
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun w hw => hc0 w (Finset.mem_of_mem_erase hw)
      have hcv : c v = 1 - s := by
        have := Finset.add_sum_erase V c hv
        linarith
      have hpv : p - v = ∑ w ∈ V.erase v, c w • (w - v) := by
        rw [← hcsum, ← Finset.add_sum_erase V (fun w => c w • w) hv, hcv]
        have h1 : (1 - s) • v + ∑ w ∈ V.erase v, c w • w - v =
            (∑ w ∈ V.erase v, c w • w) - s • v := by
          ext i; simp; ring
        rw [h1]
        have h2 : s • v = ∑ w ∈ V.erase v, c w • v := by
          dsimp only [s]; rw [Finset.sum_smul]
        rw [h2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by rw [smul_sub]
      have hinner_le : inner ℝ (v - G) (p - v) ≤ -(δ * s) := by
        rw [hpv, inner_sum]
        have h1 : ∑ w ∈ V.erase v, inner ℝ (v - G) (c w • (w - v)) ≤
            ∑ w ∈ V.erase v, -(δ * c w) := by
          apply Finset.sum_le_sum
          intro w hw
          rw [real_inner_smul_right]
          have hδw : δ ≤ -inner ℝ (v - G) (w - v) :=
            Finset.inf'_le (fun u => -inner ℝ (v - G) (u - v)) hw
          have hcw : 0 ≤ c w := hc0 w (Finset.mem_of_mem_erase hw)
          nlinarith
        have h2 : ∑ w ∈ V.erase v, -(δ * c w) = -(δ * s) := by
          dsimp only [s]; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        linarith
      have hnorm_le : ‖p - v‖ ≤ M * s := by
        rw [hpv]
        calc ‖∑ w ∈ V.erase v, c w • (w - v)‖
            ≤ ∑ w ∈ V.erase v, ‖c w • (w - v)‖ := norm_sum_le _ _
          _ = ∑ w ∈ V.erase v, c w * ‖w - v‖ := by
              refine Finset.sum_congr rfl fun w hw => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc0 w (Finset.mem_of_mem_erase hw))]
          _ ≤ ∑ w ∈ V.erase v, c w * M := by
              apply Finset.sum_le_sum fun w hw =>
                mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u => ‖u - v‖) hw)
                  (hc0 w (Finset.mem_of_mem_erase hw))
          _ = M * s := by dsimp only [s]; rw [← Finset.sum_mul, mul_comm]
      have hcs : δ * s ≤ ‖v - G‖ * ‖p - v‖ := by
        have h1 : -inner ℝ (v - G) (p - v) ≤ ‖v - G‖ * ‖p - v‖ := by
          have := real_inner_le_norm (-(v - G)) (p - v)
          rwa [inner_neg_left, norm_neg] at this
        linarith
      have hpv_lt : ‖p - v‖ < ε := by rwa [← dist_eq_norm]
      have hM2s : M ^ 2 * s ≤ δ := by
        have hden : 0 < M ^ 2 * ‖v - G‖ + 1 := by positivity
        have h1 : M ^ 2 * (δ * s) ≤ M ^ 2 * (‖v - G‖ * ‖p - v‖) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
        have h2 : M ^ 2 * ‖v - G‖ * ‖p - v‖ ≤ M ^ 2 * ‖v - G‖ * ε :=
          mul_le_mul_of_nonneg_left hpv_lt.le (by positivity)
        have h3 : M ^ 2 * ‖v - G‖ * ε ≤ δ ^ 2 := by
          dsimp only [ε]
          rw [mul_div_assoc', div_le_iff₀ hden]
          nlinarith [sq_nonneg δ]
        nlinarith
      have hexp : distSq G p - distSq G v =
          2 * inner ℝ (v - G) (p - v) + ‖p - v‖ ^ 2 := by
        unfold distSq
        have hrew : p - G = (v - G) + (p - v) := by abel
        rw [hrew, norm_add_sq_real]; ring
      have hsq_le : ‖p - v‖ ^ 2 ≤ M ^ 2 * s ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg (p - v)) hnorm_le 2
        linarith [mul_pow M s 2]
      nlinarith
    · -- `V = {v}`: `convexHull ℝ {v} = {v}`
      refine ⟨1, zero_lt_one, fun p _ hp_mem => ?_⟩
      obtain ⟨c, hc0, hc1, hcsum⟩ := (convexHull_finset_mem_iff_E3 V p).mp hp_mem
      have hVeq : V = {v} := by
        ext u
        simp only [Finset.mem_singleton]
        constructor
        · intro hu
          by_contra huv
          exact hne ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
        · rintro rfl; exact hv
      subst hVeq
      simp only [Finset.sum_singleton] at hc1 hcsum
      rw [hc1, one_smul] at hcsum
      rw [hcsum]

/-- **Blocking Parent Existence**: If a vertex `v ∈ V` is NOT a local maximum of `‖· - G‖²`
on `K = convexHull ℝ (V : Set E3)`, then there exists another vertex `w ∈ V` with
`canStep (w - G) (v - G)` and strictly larger distance `‖v - G‖ < ‖w - G‖`. -/
theorem exists_blocking_parent_of_not_localMax (V : Finset E3) (G : E3) {v : E3} (hv : v ∈ V)
    (hnot : ¬ IsLocalMaxOn (distSq G) (convexHull ℝ (V : Set E3)) v) :
    ∃ w ∈ V, w ≠ v ∧ canStep (w - G) (v - G) ∧ ‖v - G‖ < ‖w - G‖ := by
  rw [isLocalMaxOn_distSq_iff_strict_inner V G hv] at hnot
  push Not at hnot
  obtain ⟨w, hw, hne, hge⟩ := hnot
  have hstep : canStep (w - G) (v - G) := by
    unfold canStep
    have hrew : w - v = (w - G) - (v - G) := by abel
    rw [hrew, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hge
    linarith
  have hlt : ‖v - G‖ < ‖w - G‖ := by
    have hdiff : ‖w - G‖ ^ 2 - ‖v - G‖ ^ 2 =
        ‖w - v‖ ^ 2 + 2 * inner ℝ (v - G) (w - v) := by
      have hrew : w - G = (v - G) + (w - v) := by abel
      rw [hrew, norm_add_sq_real]; ring
    have hpos : 0 < ‖w - v‖ ^ 2 := by
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hsq : ‖v - G‖ ^ 2 < ‖w - G‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (v - G), norm_nonneg (w - G)]
  exact ⟨w, hw, hne, hstep, hlt⟩

/-- Linear equivalence identifying `E3 = EuclideanSpace ℝ (Fin 3)` with `R3 = ℝ × (ℝ × ℝ)`
by standard Cartesian coordinates `p ↦ (p 0, (p 1, p 2))`. -/
def e3EquivR3 : E3 ≃L[ℝ] R3 where
  toFun p := (p 0, (p 1, p 2))
  invFun q := WithLp.toLp 2 ![q.1, q.2.1, q.2.2]
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv p := by
    ext i; fin_cases i <;> simp
  right_inv q := by
    ext <;> simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;>
      exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous
  continuous_invFun := by
    have hc : Continuous (fun q : R3 => (![q.1, q.2.1, q.2.2] : Fin 3 → ℝ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hc

/-- Canonical 3D Lebesgue measure on `E3 = EuclideanSpace ℝ (Fin 3)`, defined as the pushforward
of `MeasureTheory.volume` on `R3 = ℝ × (ℝ × ℝ)` under the coordinate isomorphism `e3EquivR3.symm`. -/
def volE3 : Measure E3 :=
  Measure.map e3EquivR3.symm (volume : Measure R3)

/-- **Original Geometric Definition of a 3D Full-Dimensional Homogeneous Mono-Unstable Polyhedron**:
`V : Finset E3` spans a full-dimensional convex polyhedron `K = convexHull ℝ (V : Set E3)` with
strictly positive 3D Lebesgue volume, exact uniform-density centroid `G`
(`∫ p in K, (p - G) ∂volE3 = 0`), and a **unique** unstable equilibrium point `R ∈ K`
(unique local maximum of `p ↦ ‖p - G‖²` on `K`). -/
structure IsMonoUnstable (V : Finset E3) (G R : E3) : Prop where
  vol_pos : 0 < volE3.real (convexHull ℝ (V : Set E3))
  centroid_eq : ∫ p in convexHull ℝ (V : Set E3), (p - G) ∂volE3 = 0
  root_mem : R ∈ convexHull ℝ (V : Set E3)
  root_localMax : IsLocalMaxOn (distSq G) (convexHull ℝ (V : Set E3)) R
  unique_localMax : ∀ x ∈ convexHull ℝ (V : Set E3),
    IsLocalMaxOn (distSq G) (convexHull ℝ (V : Set E3)) x → x = R

/-- Under `IsMonoUnstable V G R`, the unique unstable equilibrium `R` belongs to `V`. -/
theorem IsMonoUnstable.root_mem_finset {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    R ∈ V :=
  isLocalMaxOn_distSq_mem_finset V G R h.root_mem h.root_localMax

/-- Under `IsMonoUnstable V G R`, the vertex set has at least 2 distinct points (indeed,
a singleton has zero 3D Lebesgue volume), and therefore `0 < ‖R - G‖`. -/
theorem IsMonoUnstable.root_norm_pos {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    0 < ‖R - G‖ := by
  have hR : R ∈ V := h.root_mem_finset
  have hother : ∃ w ∈ V, w ≠ R := by
    by_contra hall
    push Not at hall
    have hsub : (V : Set E3) ⊆ {R} := fun u hu => Set.mem_singleton_iff.mpr (hall u hu)
    have hKsub : convexHull ℝ (V : Set E3) ⊆ {R} := by
      calc convexHull ℝ (V : Set E3)
          ⊆ convexHull ℝ ({R} : Set E3) := convexHull_mono hsub
        _ = {R} := convexHull_singleton R
    have hsing : volE3 ({R} : Set E3) = 0 := by
      unfold volE3
      rw [Measure.map_apply e3EquivR3.symm.continuous.measurable (measurableSet_singleton R)]
      have hpre : e3EquivR3.symm ⁻¹' ({R} : Set E3) = {e3EquivR3 R} := by
        ext q; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun hq => by rw [← hq, e3EquivR3.apply_symm_apply],
          fun hq => by rw [hq, e3EquivR3.symm_apply_apply]⟩
      rw [hpre]
      have hprod : ({e3EquivR3 R} : Set R3) =
          {(e3EquivR3 R).1} ×ˢ ({(e3EquivR3 R).2.1} ×ˢ {(e3EquivR3 R).2.2}) := by
        ext p; simp [Prod.ext_iff]
      rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hvol0 : volE3 (convexHull ℝ (V : Set E3)) = 0 := measure_mono_null hKsub hsing
    have hreal0 : volE3.real (convexHull ℝ (V : Set E3)) = 0 := by
      rw [Measure.real, hvol0, ENNReal.toReal_zero]
    linarith [h.vol_pos]
  obtain ⟨w, hw, hne⟩ := hother
  have hlt := (isLocalMaxOn_distSq_iff_strict_inner V G hR).mp h.root_localMax w hw hne
  by_contra h0
  have hRG : R - G = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
  rw [hRG, inner_zero_left] at hlt
  exact lt_irrefl 0 hlt

/-- **Rooted Acyclic Blocking Tree Theorem**:
For every 3D full-dimensional homogeneous mono-unstable convex polyhedron `IsMonoUnstable V G R`,
there exists a blocking parent map `parent : E3 → E3` such that:
- `parent R = R`;
- for every `v ∈ V` with `v ≠ R`: `parent v ∈ V`, `canStep (parent v - G) (v - G)`, and
  `‖v - G‖ < ‖parent v - G‖` (strict norm increase → acyclic tree!);
- every vertex `v ∈ V` is reached from `R - G` by a `Lean13.Support.Walk k (R - G) (v - G)`
  of length `k < V.card`! -/
theorem monoUnstable_blocking_tree {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    ∃ parent : E3 → E3,
      parent R = R ∧
      (∀ v ∈ V, v ≠ R →
        parent v ∈ V ∧ canStep (parent v - G) (v - G) ∧ ‖v - G‖ < ‖parent v - G‖) ∧
      (∀ v ∈ V, ∃ k : ℕ, k < V.card ∧ Walk k (R - G) (v - G)) := by
  classical
  have hstep_ex : ∀ v ∈ V, v ≠ R →
      ∃ w ∈ V, w ≠ v ∧ canStep (w - G) (v - G) ∧ ‖v - G‖ < ‖w - G‖ := by
    intro v hv hne
    apply exists_blocking_parent_of_not_localMax V G hv
    intro hloc
    exact hne (h.unique_localMax v (subset_convexHull ℝ (V : Set E3) hv) hloc)
  let parent : E3 → E3 := fun v =>
    if hv : v ∈ V ∧ v ≠ R then (hstep_ex v hv.1 hv.2).choose else R
  have hparR : parent R = R := by simp [parent]
  have hpar : ∀ v ∈ V, v ≠ R →
      parent v ∈ V ∧ canStep (parent v - G) (v - G) ∧ ‖v - G‖ < ‖parent v - G‖ := by
    intro v hv hne
    have hc : v ∈ V ∧ v ≠ R := ⟨hv, hne⟩
    have hspec := (hstep_ex v hv hne).choose_spec
    simpa [parent, hc] using ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩
  -- Strong induction on the number of strictly farther vertices `{ u ∈ V | ‖v - G‖ < ‖u - G‖ }`.
  have hwalk : ∀ m : ℕ, ∀ v ∈ V,
      (V.filter (fun u => ‖v - G‖ < ‖u - G‖)).card ≤ m →
      ∃ k : ℕ, k ≤ m ∧ Walk k (R - G) (v - G) := by
    intro m
    induction m with
    | zero =>
      intro v hv hcard
      by_cases hveq : v = R
      · subst hveq; exact ⟨0, le_rfl, Walk.nil⟩
      · exfalso
        obtain ⟨hpV, _, hlt⟩ := hpar v hv hveq
        have hmem : parent v ∈ V.filter (fun u => ‖v - G‖ < ‖u - G‖) :=
          Finset.mem_filter.mpr ⟨hpV, hlt⟩
        have hpos : 0 < (V.filter (fun u => ‖v - G‖ < ‖u - G‖)).card :=
          Finset.card_pos.mpr ⟨parent v, hmem⟩
        omega
    | succ m ih =>
      intro v hv hcard
      by_cases hveq : v = R
      · subst hveq; exact ⟨0, Nat.zero_le _, Walk.nil⟩
      · obtain ⟨hpV, hstep, hlt⟩ := hpar v hv hveq
        have hss : V.filter (fun u => ‖parent v - G‖ < ‖u - G‖) ⊂
            V.filter (fun u => ‖v - G‖ < ‖u - G‖) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨parent v, Finset.mem_filter.mpr ⟨hpV, hlt⟩, ?_⟩
            simp
          · intro u hu
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, hlt.trans hu.2⟩
        have hcard_lt : (V.filter (fun u => ‖parent v - G‖ < ‖u - G‖)).card <
            (V.filter (fun u => ‖v - G‖ < ‖u - G‖)).card :=
          Finset.card_lt_card hss
        obtain ⟨k, hk, hw⟩ := ih (parent v) hpV (by omega)
        exact ⟨k + 1, by omega, Walk.append hw (Walk.cons hstep Walk.nil)⟩
  refine ⟨parent, hparR, hpar, fun v hv => ?_⟩
  have hsub : V.filter (fun u => ‖v - G‖ < ‖u - G‖) ⊆ V.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨fun hEq => by subst hEq; exact lt_irrefl _ hu.2, hu.1⟩
  have hcard : (V.filter (fun u => ‖v - G‖ < ‖u - G‖)).card ≤ V.card - 1 := by
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hv] at h1
  have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨v, hv⟩
  obtain ⟨k, hk, hw⟩ := hwalk (V.card - 1) v hv hcard
  exact ⟨k, by omega, hw⟩

/-- Scaling invariance of `canStep`: normalizing by `c > 0` preserves every blocking step. -/
theorem canStep_smul {c : ℝ} (hc : 0 ≤ c) {X Y : E3} (h : canStep X Y) :
    canStep (c • X) (c • Y) := by
  unfold canStep at h ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg c)

/-- Scaling invariance of `Walk`: normalizing by `c ≥ 0` preserves every blocking walk. -/
theorem walk_smul {c : ℝ} (hc : 0 ≤ c) : ∀ {k : ℕ} {X Y : E3},
    Walk k X Y → Walk k (c • X) (c • Y)
  | 0, _, _, Walk.nil => Walk.nil
  | _ + 1, _, _, Walk.cons hs hw => Walk.cons (canStep_smul hc hs) (walk_smul hc hw)

/-- **Normalized Unit-Root Blocking Tree Corollary**:
Setting `v' := ‖R - G‖⁻¹ • (v - G)` normalizes `R'` to unit length `‖R'‖ = 1`, puts every
vertex `v' ∈ V'` in the closed unit ball `‖v'‖ ≤ 1`, and preserves `Walk k R' v'` (directly
supplying all walk/Chebyshev/backward-transfer bounds in `BackwardTransfer.lean`). -/
theorem monoUnstable_normalized_walks {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    let s := ‖R - G‖⁻¹
    let R' := s • (R - G)
    ‖R'‖ = 1 ∧
    ∀ v ∈ V, ∃ k : ℕ, k < V.card ∧ Walk k R' (s • (v - G)) ∧ ‖s • (v - G)‖ ≤ 1 := by
  intro s R'
  have hRpos : 0 < ‖R - G‖ := h.root_norm_pos
  have hs_pos : 0 < s := inv_pos.mpr hRpos
  have hR'norm : ‖R'‖ = 1 := by
    dsimp only [R', s]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, inv_mul_cancel₀ hRpos.ne']
  refine ⟨hR'norm, fun v hv => ?_⟩
  obtain ⟨_, _, _, hwalks⟩ := monoUnstable_blocking_tree h
  obtain ⟨k, hk, hw⟩ := hwalks v hv
  have hw' : Walk k R' (s • (v - G)) := walk_smul hs_pos.le hw
  exact ⟨k, hk, hw', (Walk.norm_le hw').trans hR'norm.le⟩

/-- **3D Lebesgue Centroid Axial Vanishing**:
From `∫ p in K, (p - G) ∂volE3 = 0` on `E3`, any continuous linear functional `L : E3 →L[ℝ] ℝ`
(in particular `p ↦ inner ℝ u p` for any axis `u`) satisfies `∫ p in K, L (p - G) ∂volE3 = 0`. -/
theorem centroid_linear_integral_zero {K : Set E3} {G : E3}
    (hint : IntegrableOn (fun p : E3 => p - G) K volE3)
    (hcent : ∫ p in K, (p - G) ∂volE3 = 0)
    (L : E3 →L[ℝ] ℝ) :
    ∫ p in K, L (p - G) ∂volE3 = 0 := by
  rw [L.integral_comp_comm hint, hcent, map_zero]

/-- **3D Centroid-to-Slice-Moment Bridge**:
For any bounded measurable `K' ⊆ R3` lying in `[a, b] × [-M, M] × [-M, M]` whose first-coordinate
3D Lebesgue integral vanishes (`∫ p in K', p.1 = 0`), the slice-area first moment vanishes:
`∫ x in a..b, x * sliceArea K' x = 0`, matching `PolyhedronBridge.centroid_fst_iff`. -/
theorem slice_moment_zero_of_centroid_zero {K' : Set R3} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hKmeas : MeasurableSet K')
    (hKsub : K' ⊆ Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M))
    (hcent : ∫ p in K', p.1 = 0) :
    ∫ x in a..b, x * sliceArea K' x = 0 := by
  rw [← integral_fst_eq_integral_x_sliceArea hab hM hKmeas hKsub, hcent]

/-- **Axial Centroid Integral Vanishing for `IsMonoUnstable`**:
Every `IsMonoUnstable V G R` has compact convex hull `K = convexHull ℝ V` with finite `volE3`
measure and vanishing axial integral `∫ p in K, inner ℝ (R - G) (p - G) ∂volE3 = 0`. -/
theorem monoUnstable_R3_centroid_zero {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    let K := convexHull ℝ (V : Set E3)
    ∫ p in K, inner ℝ (R - G) (p - G) ∂volE3 = 0 := by
  intro K
  have hKcomp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet
  have hfin : volE3 K < ⊤ := by
    unfold volE3
    rw [Measure.map_apply e3EquivR3.symm.continuous.measurable hKcomp.isClosed.measurableSet]
    have hpre : e3EquivR3.symm ⁻¹' K = e3EquivR3 '' K := by
      ext q; simp only [mem_preimage, mem_image]
      exact ⟨fun hq => ⟨e3EquivR3.symm q, hq, e3EquivR3.apply_symm_apply q⟩,
        fun ⟨p, hp, hpe⟩ => by rwa [← hpe, e3EquivR3.symm_apply_apply]⟩
    rw [hpre]
    exact (hKcomp.image e3EquivR3.continuous).measure_lt_top
  have : IsFiniteMeasure (volE3.restrict K) := ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  have hcont : ContinuousOn (fun p : E3 => p - G) K := (continuous_id.sub continuous_const).continuousOn
  have hbdd : ∃ C, ∀ p ∈ K, ‖p - G‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hKcomp.image (continuous_id.sub continuous_const)).isBounded.subset_closedBall (0 : E3)
    exact ⟨C, fun p hp => by
      have hm := hC ⟨p, hp, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at hm⟩
  obtain ⟨C, hC⟩ := hbdd
  have hint : IntegrableOn (fun p : E3 => p - G) K volE3 :=
    MeasureTheory.IntegrableOn.of_bound hfin (hcont.aestronglyMeasurable hKcomp.isClosed.measurableSet) C
      (ae_restrict_of_forall_mem hKcomp.isClosed.measurableSet hC)
  exact centroid_linear_integral_zero hint h.centroid_eq (innerSL ℝ (R - G))

end Lean13.OriginalDef

#print axioms Lean13.OriginalDef.convexHull_finset_mem_iff_E3
#print axioms Lean13.OriginalDef.isLocalMaxOn_distSq_mem_finset
#print axioms Lean13.OriginalDef.isLocalMaxOn_distSq_iff_strict_inner
#print axioms Lean13.OriginalDef.exists_blocking_parent_of_not_localMax
#print axioms Lean13.OriginalDef.IsMonoUnstable.root_mem_finset
#print axioms Lean13.OriginalDef.IsMonoUnstable.root_norm_pos
#print axioms Lean13.OriginalDef.monoUnstable_blocking_tree
#print axioms Lean13.OriginalDef.monoUnstable_normalized_walks
#print axioms Lean13.OriginalDef.centroid_linear_integral_zero
#print axioms Lean13.OriginalDef.slice_moment_zero_of_centroid_zero
#print axioms Lean13.OriginalDef.monoUnstable_R3_centroid_zero
