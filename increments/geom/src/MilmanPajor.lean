import MultiplicativeBM
import ReserveChoice

/-!
The Milman–Pajor inequality for the central symmetric intersection:
for every compact convex body `K ⊂ ℝ^d` (`d ≥ 1`) with centroid `c`,
  `2⁻¹^d * volume.real K ≤ volume.real (K ∩ (2c - K))`.

Proof (7 lines modulo multiplicative Brunn–Minkowski):
Let `f(u) = volume.real (K ∩ (2u - K))` and `Z = 2⁻¹^d * volume.real K`.
By Fubini and the change of variables `(y, z) ↦ ((y+z)/2, y)` (Jacobian `2⁻ᵈ`),
`∫_K f(u) du = Z * |K|` and `∫_K f(u) * L(u - c) du = 0` for every continuous linear `L`.
By `Wang.BM.mult_bm`, `φ(u) = -log f(u)` is convex on `Ω = {u | 0 < f u}`, and
`c ∈ interior Ω` yields a supporting functional `φ c + L (u - c) ≤ φ u` on `Ω`.
Integrating against `f(u) / (Z * |K|)` and applying `log (Z / f u) ≤ Z / f u - 1`
gives `φ c ≤ -log Z`, hence `Z ≤ f c`.

Consequences:
- General `d ≥ 1`: `Exact n K` for `n ≥ 3 * d * (d + 1) * 2^d` (vs `d * (d+1)^{d+1}`).
- `d = 4`: `631 ≤ n` (down from `1540`).
- `d = 5`: `2076 ≤ n` (down from `15762`).
- `d = 6`: `5825 ≤ n` (down from `167292`).
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Pointwise
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d n m : ℕ} {K : Set (V d)} {r : ℝ}

private lemma center_mem_interior' (hk : IsConvexBody K) (hd : 0 < d) :
    center K ∈ interior K := by
  obtain ⟨x, hx⟩ := hk.2.2
  have hz : center K + (d : ℝ)⁻¹ • (center K - x) ∈ K :=
    centroid_reflection hk hd (interior_subset hx)
  have hd' : (0 : ℝ) < d := by positivity
  have h1 : (0 : ℝ) < ((d : ℝ) + 1)⁻¹ := by positivity
  have h2 : (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1)⁻¹ := by positivity
  have hsum : ((d : ℝ) + 1)⁻¹ + (d : ℝ) * ((d : ℝ) + 1)⁻¹ = 1 := by
    field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hcomb : ((d : ℝ) + 1)⁻¹ • x + ((d : ℝ) * ((d : ℝ) + 1)⁻¹) •
      (center K + (d : ℝ)⁻¹ • (center K - x)) = center K := by
    rw [smul_add, smul_smul, mul_assoc, mul_comm ((d : ℝ) + 1)⁻¹ _,
      ← mul_assoc, mul_inv_cancel₀ hd'.ne', one_mul, smul_sub]
    have hsub : ((d : ℝ) * ((d : ℝ) + 1)⁻¹) • center K =
        center K - ((d : ℝ) + 1)⁻¹ • center K := by
      rw [show (d : ℝ) * ((d : ℝ) + 1)⁻¹ = 1 - ((d : ℝ) + 1)⁻¹ by
        field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]; ring, sub_smul, one_smul]
    rw [hsub]; abel
  rw [← hcomb]
  exact hk.2.1.combo_interior_self_mem_interior hx hz h1 h2 hsum

private lemma lens_self_convex_combo (hk : Convex ℝ K) (u v : V d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • lens K (u + u) + t • lens K (v + v) ⊆
      lens K (((1 - t) • u + t • v) + ((1 - t) • u + t • v)) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨hk ha.1 hb.1 h1t ht.1 (sub_add_cancel _ _), ?_⟩
  change ((1 - t) • u + t • v) + ((1 - t) • u + t • v) - ((1 - t) • a + t • b) ∈ K
  have heq : ((1 - t) • u + t • v) + ((1 - t) • u + t • v) - ((1 - t) • a + t • b) =
      (1 - t) • (u + u - a) + t • (v + v - b) := by
    simp only [smul_add, smul_sub]; abel
  rw [heq]
  exact hk ha.2 hb.2 h1t ht.1 (sub_add_cancel _ _)

private lemma lens_mid_mem (hk : Convex ℝ K) {u : V d} (hpos : 0 < volume.real (lens K (u + u))) :
    u ∈ K := by
  have hne : (lens K (u + u)).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, hx⟩ := hne
  have heq : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • (u + u - x) = u := by
    rw [← smul_add, add_sub_cancel, ← two_smul ℝ u, smul_smul]; norm_num
  rw [← heq]
  exact hk hx.1 hx.2 (by norm_num) (by norm_num) (by norm_num)

private lemma lens_vol_measurable (hk : IsCompact K) :
    Measurable (fun u : V d => volume.real (lens K (u + u))) := by
  let S : Set (V d × V d) := {p | p.2 ∈ K ∧ p.1 + p.1 - p.2 ∈ K}
  have hS : MeasurableSet S :=
    (hk.measurableSet.preimage measurable_snd).inter
      (hk.measurableSet.preimage (((measurable_fst.add measurable_fst).sub measurable_snd)))
  have hm : Measurable (fun u : V d => volume (Prod.mk u ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  exact hm.ennreal_toReal

private lemma lens_vol_le (hk : IsCompact K) (u : V d) :
    volume.real (lens K (u + u)) ≤ volume.real K :=
  measureReal_mono inter_subset_left hk.measure_lt_top.ne

/-- Change-of-variables identity for `u ↦ |K ∩ (2u - K)|` weighted by `g`. -/
private lemma lens_moment (hk : IsConvexBody K) {g : V d → ℝ} (hg : Continuous g) :
    ∫ u in K, volume.real (lens K (u + u)) * g u =
      ((2 : ℝ)⁻¹) ^ d * ∫ y in K, ∫ z in K, g ((2 : ℝ)⁻¹ • (y + z)) := by
  classical
  let f (u : V d) := volume.real (lens K (u + u))
  have hf_meas : Measurable f := lens_vol_measurable hk.1
  have hK : MeasurableSet K := hk.1.measurableSet
  -- Represent `∫ u in K, f u * g u` as a double integral over `(u, x)`.
  let H : V d × V d → ℝ := fun p =>
    if p.2 ∈ K ∧ p.1 + p.1 - p.2 ∈ K then g p.1 else 0
  have hS_meas : MeasurableSet {p : V d × V d | p.2 ∈ K ∧ p.1 + p.1 - p.2 ∈ K} :=
    (hK.preimage measurable_snd).inter
      (hK.preimage ((measurable_fst.add measurable_fst).sub measurable_snd))
  have hH_meas : Measurable H := by
    have : H = {p : V d × V d | p.2 ∈ K ∧ p.1 + p.1 - p.2 ∈ K}.indicator (fun p => g p.1) := by
      ext p; simp [H, Set.indicator]
    rw [this]; exact (hg.comp continuous_fst).measurable.indicator hS_meas
  obtain ⟨R, _, hR⟩ := hk.1.isBounded.exists_pos_norm_le
  obtain ⟨M, hM'⟩ := (isCompact_closedBall (0 : V d) R).exists_bound_of_continuousOn hg.continuousOn
  have hM : ∀ u ∈ K, ‖g u‖ ≤ M := fun u hu =>
    hM' u (by simpa [Metric.mem_closedBall, dist_zero_right] using hR u hu)
  have hH_int : Integrable H (volume.prod volume) := by
    let B := K ×ˢ K
    have hB : IsCompact B := hk.1.prod hk.1
    refine ((integrableOn_const (C := M) hB.measure_lt_top.ne).integrable_indicator
      hB.measurableSet).mono' hH_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    by_cases hp : p.2 ∈ K ∧ p.1 + p.1 - p.2 ∈ K
    · have hp1 : p.1 ∈ K := by
        have heq : (2 : ℝ)⁻¹ • p.2 + (2 : ℝ)⁻¹ • (p.1 + p.1 - p.2) = p.1 := by
          rw [← smul_add, add_sub_cancel, ← two_smul ℝ p.1, smul_smul]; norm_num
        rw [← heq]; exact hk.2.1 hp.1 hp.2 (by norm_num) (by norm_num) (by norm_num)
      have hmem : p ∈ B := ⟨hp1, hp.1⟩
      simpa [H, hp, Set.indicator_of_mem hmem] using hM p.1 hp1
    · simp [H, hp, Set.indicator_nonneg (fun _ _ => (norm_nonneg (g (center K))).trans (hM _ (center_mem hk)))]
  have hLHS : ∫ u in K, f u * g u = ∫ p : V d × V d, H p ∂(volume.prod volume) := by
    rw [integral_prod _ hH_int]
    have hinner (u : V d) : ∫ x : V d, H (u, x) = f u * g u := by
      have : (fun x : V d => H (u, x)) = (lens K (u + u)).indicator (fun _ => g u) := by
        ext x; simp [H, Set.indicator, lens]
      rw [this, integral_indicator (lens_compact hk.1 (u + u)).measurableSet,
        setIntegral_const, smul_eq_mul]
    simp_rw [hinner]
    rw [← integral_indicator hK]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ K
    · simp [Set.indicator_of_mem hu]
    · have hfz : f u = 0 := by
        by_contra hne
        have hp : 0 < f u := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
        exact hu (lens_mid_mem hk.2.1 hp)
      simp [Set.indicator_of_notMem hu, hfz]
  rw [hLHS]
  -- Change variables `Φ (y, z) = ((2:ℝ)⁻¹ • (y + z), y)` via shear + scale + swap.
  let e1 : V d × V d ≃ᵐ V d × V d :=
    { toFun := fun p => (p.1, p.1 + p.2)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  have hmp1 : MeasurePreserving e1 (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume)
      (measurable_fst.add measurable_snd)
      (Eventually.of_forall fun y => (measurePreserving_add_left volume y).map_eq)
  let e_swap : V d × V d ≃ᵐ V d × V d := MeasurableEquiv.prodComm
  have hmp_swap : MeasurePreserving e_swap (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hscale_int (F : V d × V d → ℝ) (hFm : Integrable F (volume.prod volume)) :
      ∫ p : V d × V d, F (p.1, (2 : ℝ)⁻¹ • p.2) ∂(volume.prod volume) =
        (2 : ℝ) ^ d * ∫ p : V d × V d, F p ∂(volume.prod volume) := by
    have hsm : MeasurePreserving (fun y : V d => (2 : ℝ)⁻¹ • y) volume
        (ENNReal.ofReal ((2 : ℝ) ^ d) • volume) := by
      refine ⟨by fun_prop, ?_⟩
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply, smul_eq_mul]
      have hpre : (fun y : V d => (2 : ℝ)⁻¹ • y) ⁻¹' s = (2 : ℝ) • s := by
        ext y; simp [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [hpre, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 2),
        finrank_euclideanSpace_fin]
    let e_scale : V d × V d ≃ᵐ V d × V d :=
      { toFun := fun p => (p.1, (2 : ℝ)⁻¹ • p.2)
        invFun := fun p => (p.1, (2 : ℝ) • p.2)
        left_inv := fun ⟨x, y⟩ => by ext <;> simp [smul_smul]
        right_inv := fun ⟨x, y⟩ => by ext <;> simp [smul_smul]
        measurable_toFun := measurable_fst.prodMk (measurable_snd.const_smul ((2 : ℝ)⁻¹))
        measurable_invFun := measurable_fst.prodMk (measurable_snd.const_smul (2 : ℝ)) }
    have hmp' : MeasurePreserving e_scale
        (volume.prod volume) (volume.prod (ENNReal.ofReal ((2 : ℝ) ^ d) • volume)) :=
      (MeasurePreserving.id volume).prod hsm
    have heq := hmp'.integral_comp' (g := F)
    rw [Measure.prod_smul_right, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at heq
    exact heq
  have h1 : ∫ p : V d × V d, H p ∂(volume.prod volume) =
      ∫ p : V d × V d, H (p.2, p.1) ∂(volume.prod volume) :=
    (hmp_swap.integral_comp' (g := H)).symm
  rw [h1]
  have h2 := hscale_int (fun p : V d × V d => H (p.2, p.1))
    (hmp_swap.integrable_comp_of_integrable hH_int)
  have h3 : (2 : ℝ) ^ d * ∫ p : V d × V d, H (p.2, p.1) ∂(volume.prod volume) =
      ∫ p : V d × V d, H ((2 : ℝ)⁻¹ • p.2, p.1) ∂(volume.prod volume) := h2.symm
  have h4 : ∫ p : V d × V d, H ((2 : ℝ)⁻¹ • p.2, p.1) ∂(volume.prod volume) =
      ∫ p : V d × V d, H ((2 : ℝ)⁻¹ • (p.1 + p.2), p.1) ∂(volume.prod volume) :=
    (hmp1.integral_comp' (g := fun p : V d × V d => H ((2 : ℝ)⁻¹ • p.2, p.1))).symm
  have hprod_eq : (fun p : V d × V d => H ((2 : ℝ)⁻¹ • (p.1 + p.2), p.1)) =
      fun p : V d × V d => if p.1 ∈ K ∧ p.2 ∈ K then g ((2 : ℝ)⁻¹ • (p.1 + p.2)) else 0 := by
    ext ⟨y, z⟩
    have heq : (2 : ℝ)⁻¹ • (y + z) + (2 : ℝ)⁻¹ • (y + z) - y = z := by
      rw [← two_smul ℝ ((2 : ℝ)⁻¹ • (y + z)), smul_smul]; norm_num
    simp only [H, heq]
  have hrhs_int : Integrable
      (fun p : V d × V d => if p.1 ∈ K ∧ p.2 ∈ K then g ((2 : ℝ)⁻¹ • (p.1 + p.2)) else 0)
      (volume.prod volume) := by
    let B := K ×ˢ K
    have hB : IsCompact B := hk.1.prod hk.1
    refine ((integrableOn_const (C := M) hB.measure_lt_top.ne).integrable_indicator
      hB.measurableSet).mono' ?_ (Eventually.of_forall fun p => ?_)
    · have : (fun p : V d × V d => if p.1 ∈ K ∧ p.2 ∈ K then g ((2 : ℝ)⁻¹ • (p.1 + p.2)) else 0) =
          B.indicator (fun p => g ((2 : ℝ)⁻¹ • (p.1 + p.2))) := by
        ext p; simp [B, Set.indicator]
      rw [this]
      exact (show Continuous (fun p : V d × V d => g ((2 : ℝ)⁻¹ • (p.1 + p.2))) by fun_prop).measurable.indicator
        hB.measurableSet |>.aestronglyMeasurable
    · by_cases hp : p.1 ∈ K ∧ p.2 ∈ K
      · have hmid : (2 : ℝ)⁻¹ • (p.1 + p.2) ∈ K := by
          rw [smul_add]; exact hk.2.1 hp.1 hp.2 (by norm_num) (by norm_num) (by norm_num)
        simpa [B, hp] using hM _ hmid
      · simp [B, hp]
  have h5 : ∫ p : V d × V d, H ((2 : ℝ)⁻¹ • (p.1 + p.2), p.1) ∂(volume.prod volume) =
      ∫ y in K, ∫ z in K, g ((2 : ℝ)⁻¹ • (y + z)) := by
    rw [hprod_eq, integral_prod _ hrhs_int]
    have hrow (y : V d) :
        (∫ z : V d, if y ∈ K ∧ z ∈ K then g ((2 : ℝ)⁻¹ • (y + z)) else 0) =
          if y ∈ K then ∫ z in K, g ((2 : ℝ)⁻¹ • (y + z)) else 0 := by
      by_cases hy : y ∈ K
      · simp only [hy, true_and, ↓reduceIte]
        rw [← integral_indicator hK]; rfl
      · simp [hy]
    simp_rw [hrow]
    rw [← integral_indicator hK]; rfl
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [← h5, ← h4, ← h3, inv_pow, inv_mul_cancel_left₀ h2pos.ne']

private lemma convexOn_supporting_functional {Ω : Set (V d)} {φ : V d → ℝ} {c : V d}
    {r M₀ : ℝ} (hφ : ConvexOn ℝ Ω φ) (hr : 0 < r)
    (hball_sub : Metric.ball c r ⊆ Ω) (hball_le : ∀ u ∈ Metric.ball c r, φ u ≤ M₀) :
    ∃ L : V d →L[ℝ] ℝ, ∀ u ∈ Ω, φ c + L (u - c) ≤ φ u := by
  let epi : Set (V d × ℝ) := {p | p.1 ∈ Ω ∧ φ p.1 ≤ p.2}
  have hepi_conv : Convex ℝ epi := by
    rintro ⟨u, s⟩ ⟨hu, hs⟩ ⟨v, t⟩ ⟨hv, ht⟩ a b ha hb hab
    refine ⟨hφ.1 hu hv ha hb hab, ?_⟩
    calc φ (a • u + b • v) ≤ a * φ u + b * φ v := hφ.2 hu hv ha hb hab
      _ ≤ a * s + b * t := add_le_add (mul_le_mul_of_nonneg_left hs ha)
          (mul_le_mul_of_nonneg_left ht hb)
  let U : Set (V d × ℝ) := Metric.ball c r ×ˢ Ioi M₀
  have hU_open : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioi
  have hU_sub : U ⊆ epi := fun p ⟨hu, ht⟩ => ⟨hball_sub hu, (hball_le p.1 hu).trans ht.le⟩
  have hcU : (c, M₀ + 1) ∈ U := ⟨Metric.mem_ball_self hr, show M₀ < M₀ + 1 by linarith⟩
  have hnot_int : (c, φ c) ∉ interior epi := by
    intro hmem
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
    have hpt : (c, φ c - ε / 2) ∈ Metric.ball (c, φ c) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, max_lt_iff]
      exact ⟨hε, by rw [show φ c - ε / 2 - φ c = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith⟩
    have := (hsub hpt).2
    linarith
  obtain ⟨Λ, hΛ⟩ := geometric_hahn_banach_open_point hepi_conv.interior isOpen_interior hnot_int
  have hU_int : U ⊆ interior epi := interior_maximal hU_sub hU_open
  let α : ℝ := Λ (0, 1)
  have hα_le : α ≤ 0 := by
    by_contra! hpos
    let t := M₀ + 1 + max 0 ((Λ (c, φ c) - Λ (c, M₀ + 1)) / α + 1)
    have hpt : (c, t) ∈ U := ⟨Metric.mem_ball_self hr, by
      change M₀ < t; have := le_max_left 0 ((Λ (c, φ c) - Λ (c, M₀ + 1)) / α + 1); linarith⟩
    have hlt := hΛ (c, t) (hU_int hpt)
    have heq : (c, t) = (c, M₀ + 1) + (t - (M₀ + 1)) • ((0 : V d), (1 : ℝ)) := by
      ext <;> simp
    rw [heq, map_add, map_smul, smul_eq_mul] at hlt
    have hge : (Λ (c, φ c) - Λ (c, M₀ + 1)) / α + 1 ≤ t - (M₀ + 1) := by
      dsimp only [t]; linarith [le_max_right 0 ((Λ (c, φ c) - Λ (c, M₀ + 1)) / α + 1)]
    have hmul : Λ (c, φ c) - Λ (c, M₀ + 1) + α ≤ (t - (M₀ + 1)) * α := by
      have := mul_le_mul_of_nonneg_right hge hpos.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  have hα_neg : α < 0 := by
    refine hα_le.lt_of_ne fun h0 => ?_
    have hlt := hΛ (c, M₀ + 1) (hU_int hcU)
    have heq : (c, M₀ + 1) = (c, φ c) + (M₀ + 1 - φ c) • ((0 : V d), (1 : ℝ)) := by
      ext <;> simp
    rw [heq, map_add, map_smul, smul_eq_mul, show Λ (0, 1) = α from rfl, h0, mul_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  let L : V d →L[ℝ] ℝ := (-α)⁻¹ • Λ.comp (ContinuousLinearMap.inl ℝ (V d) ℝ)
  refine ⟨L, fun u hu => ?_⟩
  have hdecomp (p : V d × ℝ) : (-α)⁻¹ * Λ p = L p.1 - p.2 := by
    have hp : p = (p.1, (0 : ℝ)) + p.2 • ((0 : V d), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, smul_eq_mul, show Λ (0, 1) = α from rfl]
    change (-α)⁻¹ * (Λ (p.1, 0) + p.2 * α) = (-α)⁻¹ * Λ (p.1, 0) - p.2
    field_simp [hα_neg.ne]
    ring
  have hstep (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
      φ c + (1 - s) * L (u - c) < (1 - s) * φ u + s * (M₀ + 1) := by
    let q : V d × ℝ := s • (c, M₀ + 1) + (1 - s) • (u, φ u)
    have hq_int : q ∈ interior epi :=
      hepi_conv.combo_interior_self_mem_interior (hU_int hcU) ⟨hu, le_rfl⟩
        hs0 (sub_nonneg.mpr hs1.le) (by ring)
    have hlt := mul_lt_mul_of_pos_left (hΛ q hq_int) (inv_pos.mpr (neg_pos.mpr hα_neg))
    rw [hdecomp q, hdecomp (c, φ c)] at hlt
    have hq1 : q.1 = c + (1 - s) • (u - c) := by
      dsimp only [q]
      simp only [Prod.fst_add, Prod.smul_fst]
      simp only [smul_sub, sub_smul, one_smul]; abel
    have hq2 : q.2 = (1 - s) * φ u + s * (M₀ + 1) := by
      dsimp only [q]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    rw [hq1, hq2, map_add, map_smul, smul_eq_mul] at hlt
    linarith
  by_contra! hbad
  have hgap : 0 < φ c + L (u - c) - φ u := by linarith
  let D := |L (u - c)| + |M₀ + 1 - φ u| + 1
  have hD : 0 < D := by positivity
  let s := min (1 / 2) ((φ c + L (u - c) - φ u) / (2 * D))
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hgap (by linarith))
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hst := hstep s hs0 hs1
  have hs_le : s * D ≤ (φ c + L (u - c) - φ u) / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((φ c + L (u - c) - φ u) / (2 * D))) hD.le
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hD.ne'] at this
  have hb1 : s * L (u - c) ≤ s * |L (u - c)| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
  have hb2 : s * (M₀ + 1 - φ u) ≤ s * |M₀ + 1 - φ u| := mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
  nlinarith [hs_le, hb1, hb2]

set_option maxHeartbeats 800000 in
/-- The Milman–Pajor inequality: `2⁻ᵈ |K| ≤ |K ∩ (2c - K)|` for every compact
convex body `K ⊂ ℝ^d` (`d ≥ 1`) with centroid `c`. -/
theorem milman_pajor (hk : IsConvexBody K) (hd : 0 < d) :
    ((2 : ℝ)⁻¹) ^ d * volume.real K ≤ volume.real (centralPart K) := by
  let c := center K
  let f (u : V d) := volume.real (lens K (u + u))
  let Ω : Set (V d) := {u | 0 < f u}
  let φ (u : V d) := -Real.log (f u)
  have hV : 0 < volume.real K := body_real_pos hk
  let Z : ℝ := ((2 : ℝ)⁻¹) ^ d * volume.real K
  have hZ : 0 < Z := by unfold Z; positivity
  have hK : MeasurableSet K := hk.1.measurableSet
  have hf_meas : Measurable f := lens_vol_measurable hk.1
  have hΩ_sub : Ω ⊆ K := fun _ hu => lens_mid_mem hk.2.1 hu
  have hΩ_meas : MeasurableSet Ω := measurableSet_lt measurable_const hf_meas
  -- Convexity of `Ω` and `φ` on `Ω` via multiplicative Brunn–Minkowski.
  have hφ_conv : ConvexOn ℝ Ω φ := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv a b ha hb hab
      by_cases ha0 : a = 0
      · subst a; simp only [zero_add] at hab; subst b; simpa using hv
      by_cases hb0 : b = 0
      · subst b; simp only [add_zero] at hab; subst a; simpa using hu
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hb1 : b < 1 := by linarith [lt_of_le_of_ne ha (Ne.symm ha0)]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      have hbm := BM.mult_bm (lens_compact hk.1 (u + u)) (lens_compact hk.1 (v + v))
        (lens_compact hk.1 (((1 - b) • u + b • v) + ((1 - b) • u + b • v)))
        hb' hb1 (lens_self_convex_combo hk.2.1 u v ⟨hb'.le, hb1.le⟩)
      exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)) hbm
    · intro u hu v hv a b ha hb hab
      by_cases ha0 : a = 0
      · subst a; simp only [zero_add] at hab; subst b; simp
      by_cases hb0 : b = 0
      · subst b; simp only [add_zero] at hab; subst a; simp
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hb1 : b < 1 := by linarith [lt_of_le_of_ne ha (Ne.symm ha0)]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      have hbm := BM.mult_bm (lens_compact hk.1 (u + u)) (lens_compact hk.1 (v + v))
        (lens_compact hk.1 (((1 - b) • u + b • v) + ((1 - b) • u + b • v)))
        hb' hb1 (lens_self_convex_combo hk.2.1 u v ⟨hb'.le, hb1.le⟩)
      have hlog := Real.log_le_log
        (mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)) hbm
      rw [Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.rpow_pos_of_pos hv _).ne',
        Real.log_rpow hu, Real.log_rpow hv] at hlog
      change -Real.log (f ((1 - b) • u + b • v)) ≤ (1 - b) * (-Real.log (f u)) + b * (-Real.log (f v))
      linarith
  -- Uniform positive lower bound for `f` on a ball around `c`.
  have hc_int : c ∈ interior K := center_mem_interior' hk hd
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc_int)
  have hball_sub (u : V d) (hu : u ∈ Metric.ball c (δ / 4)) :
      Metric.ball c (δ / 2) ⊆ lens K (u + u) := by
    intro x hx
    have hx' : dist x c < δ / 2 := hx
    have hu' : dist u c < δ / 4 := hu
    refine ⟨hball (show dist x c < δ by linarith), ?_⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : u + u - x - c = (2 : ℝ) • (u - c) - (x - c) := by
      rw [two_smul]; abel
    rw [heq]
    calc ‖(2 : ℝ) • (u - c) - (x - c)‖
        ≤ ‖(2 : ℝ) • (u - c)‖ + ‖x - c‖ := norm_sub_le _ _
      _ = 2 * dist u c + dist x c := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm, dist_eq_norm]
      _ < δ := by linarith
  let m₀ : ℝ := volume.real (Metric.ball c (δ / 2))
  have hm₀ : 0 < m₀ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume c (by linarith)).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hf_ball (u : V d) (hu : u ∈ Metric.ball c (δ / 4)) : m₀ ≤ f u :=
    measureReal_mono (hball_sub u hu) (lens_compact hk.1 (u + u)).measure_lt_top.ne
  have hball_Ω : Metric.ball c (δ / 4) ⊆ Ω :=
    fun u hu => hm₀.trans_le (hf_ball u hu)
  have hc_Ω : c ∈ Ω := hball_Ω (Metric.mem_ball_self (by linarith))
  -- Supporting continuous linear functional to `φ` at `c` via open epigraph interior.
  obtain ⟨L, hsupp⟩ := convexOn_supporting_functional hφ_conv (by linarith : 0 < δ / 4) hball_Ω
    (fun u hu => neg_le_neg (Real.log_le_log hm₀ (hf_ball u hu)))
  -- Moment identities for `f` on `K` (and hence on `Ω`).
  have hf_int_K : ∫ u in K, f u = Z * volume.real K := by
    have h := lens_moment hk (g := fun _ => (1 : ℝ)) continuous_const
    simp only [mul_one, setIntegral_const, smul_eq_mul] at h
    rw [h]; unfold Z; ring
  have hfL_int_K : ∫ u in K, f u * L (u - c) = 0 := by
    have h := lens_moment hk (g := fun u => L (u - c)) (L.continuous.comp (continuous_id.sub continuous_const))
    have hinner (y : V d) (hy : y ∈ K) :
        ∫ z in K, L ((2 : ℝ)⁻¹ • (y + z) - c) = (2 : ℝ)⁻¹ * volume.real K * L (y - c) := by
      have hrew (z : V d) : L ((2 : ℝ)⁻¹ • (y + z) - c) = (2 : ℝ)⁻¹ * L (y - c) + (2 : ℝ)⁻¹ * L (z - c) := by
        have : (2 : ℝ)⁻¹ • (y + z) - c = (2 : ℝ)⁻¹ • (y - c) + (2 : ℝ)⁻¹ • (z - c) := by
          rw [← smul_add, show (y - c) + (z - c) = (y + z) - (2 : ℝ) • c by rw [two_smul]; abel,
            smul_sub, smul_smul]; norm_num
        rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp_rw [hrew]
      have hLz : IntegrableOn (fun z => L (z - c)) K :=
        (L.continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact hk.1
      rw [integral_add (integrableOn_const (C := (2 : ℝ)⁻¹ * L (y - c)) hk.1.measure_lt_top.ne) (hLz.const_mul _),
        setIntegral_const, smul_eq_mul, integral_const_mul]
      have hzero : ∫ z in K, L (z - c) = 0 := by
        have := uniformOn_probability hk
        have h1 : ∫ z, L (z - c) ∂uniformOn K = 0 := by
          rw [integral_congr_ae (Eventually.of_forall fun z => map_sub L z c),
            integral_sub (L.integrable_comp (id_int hk)) (integrable_const _),
            L.integral_comp_comm (id_int hk), integral_const, probReal_univ, one_smul]
          exact sub_self _
        rw [uniformOn, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (ENNReal.toReal_pos
          (by intro he; exact hV.ne' (by simp [Measure.real, he])) hk.1.measure_lt_top.ne).ne')
      rw [hzero, mul_zero, add_zero]; ring
    rw [h, setIntegral_congr_fun hK hinner, integral_const_mul]
    have hzero : ∫ y in K, L (y - c) = 0 := by
      have := uniformOn_probability hk
      have h1 : ∫ y, L (y - c) ∂uniformOn K = 0 := by
        rw [integral_congr_ae (Eventually.of_forall fun y => map_sub L y c),
          integral_sub (L.integrable_comp (id_int hk)) (integrable_const _),
          L.integral_comp_comm (id_int hk), integral_const, probReal_univ, one_smul]
        exact sub_self _
      rw [uniformOn, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (ENNReal.toReal_pos
        (by intro he; exact hV.ne' (by simp [Measure.real, he])) hk.1.measure_lt_top.ne).ne')
    rw [hzero, mul_zero, mul_zero]
  -- Integrability of `f`, `f * L(u - c)`, and `f * (-log f)` on `Ω`.
  have hf_on_Ω : ∫ u in Ω, f u = Z * volume.real K := by
    rw [← hf_int_K, ← integral_indicator hΩ_meas, ← integral_indicator hK]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Ω
    · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (hΩ_sub hu)]
    · have h0 : f u = 0 := le_antisymm (not_lt.mp hu) measureReal_nonneg
      simp [h0, Set.indicator]
  have hfL_on_Ω : ∫ u in Ω, f u * L (u - c) = 0 := by
    rw [← hfL_int_K, ← integral_indicator hΩ_meas, ← integral_indicator hK]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Ω
    · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (hΩ_sub hu)]
    · have h0 : f u = 0 := le_antisymm (not_lt.mp hu) measureReal_nonneg
      simp [h0, Set.indicator]
  have hf_intOn : IntegrableOn f Ω := by
    refine (integrableOn_const (C := volume.real K)
      ((measure_mono hΩ_sub).trans_lt hk.1.measure_lt_top).ne).mono'
      hf_meas.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact lens_vol_le hk.1 u
  have hfL_intOn : IntegrableOn (fun u => f u * L (u - c)) Ω := by
    obtain ⟨B, hB⟩ := hk.1.exists_bound_of_continuousOn
      (L.continuous.comp (continuous_id.sub continuous_const)).continuousOn
    refine (integrableOn_const (C := volume.real K * B)
      ((measure_mono hΩ_sub).trans_lt hk.1.measure_lt_top).ne).mono'
      (hf_meas.mul (L.continuous.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul (lens_vol_le hk.1 u) (hB u (hΩ_sub hu)) (abs_nonneg _) measureReal_nonneg
  have hflog_intOn : IntegrableOn (fun u => f u * φ u) Ω := by
    let C := max 1 ((volume.real K) ^ 2)
    refine (integrableOn_const (C := C)
      ((measure_mono hΩ_sub).trans_lt hk.1.measure_lt_top).ne).mono'
      (hf_meas.mul (Real.measurable_log.comp hf_meas).neg).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with u hu
    have hpos : 0 < f u := hu
    have hle : f u ≤ volume.real K := lens_vol_le hk.1 u
    have h1 : f u * Real.log (f u) ≤ (volume.real K) ^ 2 := by
      calc f u * Real.log (f u)
          ≤ f u * (f u - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
        _ ≤ (volume.real K) ^ 2 := by nlinarith
    have h2 : f u * (-Real.log (f u)) ≤ 1 := by
      have hi : Real.log ((f u)⁻¹) ≤ (f u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hi
      have hm := mul_le_mul_of_nonneg_left hi hpos.le
      rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hm
      linarith
    rw [Real.norm_eq_abs]; dsimp only [φ]
    rw [abs_le]
    exact ⟨by linarith [le_max_right 1 ((volume.real K) ^ 2)],
      h2.trans (le_max_left 1 ((volume.real K) ^ 2))⟩
  -- Integrate the supporting inequality `φ c + L (u - c) ≤ φ u` weighted by `f u` over `Ω`.
  have h1 : ∫ u in Ω, f u * (φ c + L (u - c)) ≤ ∫ u in Ω, f u * φ u :=
    setIntegral_mono_on
      ((hf_intOn.mul_const (φ c)).add hfL_intOn |>.congr (Eventually.of_forall fun u => by simp [mul_add]))
      hflog_intOn hΩ_meas fun u hu => mul_le_mul_of_nonneg_left (hsupp u hu) hu.le
  have h1_eval : ∫ u in Ω, f u * (φ c + L (u - c)) = Z * volume.real K * φ c := by
    have : (fun u => f u * (φ c + L (u - c))) = (fun u => f u * φ c + f u * L (u - c)) :=
      funext fun u => mul_add _ _ _
    rw [this, integral_add (hf_intOn.mul_const (φ c)) hfL_intOn,
      integral_mul_const, hf_on_Ω, hfL_on_Ω, add_zero]
  rw [h1_eval] at h1
  -- Bound `∫_Ω f u * (log Z - log (f u)) ≤ 0` via `log (Z / f u) ≤ Z / f u - 1`.
  have h2 : ∫ u in Ω, f u * (Real.log Z + φ u) ≤ ∫ u in Ω, (Z - f u) := by
    refine setIntegral_mono_on
      (((hf_intOn.mul_const (Real.log Z)).add hflog_intOn).congr
        (Eventually.of_forall fun u => by simp [mul_add]))
      ((integrableOn_const ((measure_mono hΩ_sub).trans_lt hk.1.measure_lt_top).ne).sub hf_intOn)
      hΩ_meas fun u hu => ?_
    have hu' : 0 < f u := hu
    have hi := Real.log_le_sub_one_of_pos (div_pos hZ hu')
    rw [Real.log_div hZ.ne' hu'.ne'] at hi
    have hm := mul_le_mul_of_nonneg_left hi hu'.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hu'.ne', mul_one] at hm
    dsimp only [φ]; linarith
  have h2_lhs : ∫ u in Ω, f u * (Real.log Z + φ u) =
      Z * volume.real K * Real.log Z + ∫ u in Ω, f u * φ u := by
    have : (fun u => f u * (Real.log Z + φ u)) = (fun u => f u * Real.log Z + f u * φ u) :=
      funext fun u => mul_add _ _ _
    rw [this, integral_add (hf_intOn.mul_const _) hflog_intOn, integral_mul_const, hf_on_Ω]
  have h2_rhs : ∫ u in Ω, (Z - f u) ≤ 0 := by
    rw [integral_sub (integrableOn_const (C := Z) ((measure_mono hΩ_sub).trans_lt hk.1.measure_lt_top).ne) hf_intOn,
      setIntegral_const, smul_eq_mul, hf_on_Ω]
    have hΩV : volume.real Ω ≤ volume.real K := measureReal_mono hΩ_sub hk.1.measure_lt_top.ne
    nlinarith [hZ.le]
  rw [h2_lhs] at h2
  have hcomb : Z * volume.real K * (Real.log Z + φ c) ≤ 0 := by linarith
  have hlog_le : Real.log Z ≤ Real.log (f c) := by
    have := nonpos_of_mul_nonpos_right hcomb (mul_pos hZ hV)
    dsimp only [φ] at this; linarith
  exact (Real.log_le_log_iff hZ hc_Ω).mp hlog_le

lemma by_milman_pajor (hk : IsConvexBody K) (hd : 0 < d)
    (hm : Even m) (hm' : 0 < m) (hr : 0 ≤ r) (hr' : r ≤ m)
    (hb : (m : ℝ) * 2 ^ d ≤ (n : ℝ) * (1 - r / m) ^ d) :
    Affordable K n m r := by
  refine ⟨hm, hm', hr, hr', ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (milman_pajor hk hd) (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_right hb (measureReal_nonneg (μ := volume) (s := centralPart K))
  have h3 : (m : ℝ) * (2 ^ d * (((2 : ℝ)⁻¹) ^ d * volume.real K)) = (m : ℝ) * volume.real K := by
    rw [← mul_assoc ((2 : ℝ) ^ d), ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_pow, one_mul]
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ d)).mp
  calc (2 : ℝ) ^ d * ((m : ℝ) * volume.real K)
      = (m : ℝ) * 2 ^ d * volume.real K := by ring
    _ = (m : ℝ) * 2 ^ d * (2 ^ d * (((2 : ℝ)⁻¹) ^ d * volume.real K)) := by
        congr 1; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
    _ = (2 : ℝ) ^ d * ((m : ℝ) * 2 ^ d * (((2 : ℝ)⁻¹) ^ d * volume.real K)) := by ring
    _ ≤ (2 : ℝ) ^ d * ((m : ℝ) * 2 ^ d * volume.real (centralPart K)) := by
        have := mul_le_mul_of_nonneg_left (milman_pajor hk hd) (by positivity : (0 : ℝ) ≤ 2 ^ d * ((m : ℝ) * 2 ^ d))
        linarith only [this]
    _ = (2 : ℝ) ^ d * ((m : ℝ) * 2 ^ d * volume.real (centralPart K)) := rfl
    _ ≤ (2 : ℝ) ^ d * ((n : ℝ) * (1 - r / m) ^ d * volume.real (centralPart K)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 : ℝ) ^ d * ((n : ℝ) * ((1 - r / m) ^ d * volume.real (centralPart K))) := by ring

/-- Single-exponential universal bound valid in every dimension `d ≥ 1`:
`3 * d * (d + 1) * 2^d ≤ n` suffices for complete mixability of every convex body
(improving `d * (d + 1)^(d + 1)` from `explicit_count`). -/
theorem milman_pajor_explicit (d : ℕ) (K : Set (V d)) (n : ℕ)
    (hd : 1 ≤ d) (hk : IsConvexBody K) (hn : 3 * d * (d + 1) * 2 ^ d ≤ n) : Exact n K := by
  let m := d * (d + 1)
  have hm : d ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  have hmn : m ≤ n := by
    have : 1 ≤ 3 * 2 ^ d := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      omega
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * (3 * 2 ^ d) := Nat.mul_le_mul_left m this
      _ = 3 * d * (d + 1) * 2 ^ d := by unfold m; ring
      _ ≤ n := hn
  apply sufficient_count hk hd (Nat.even_mul_succ_self d) hm hmn
  have hd' : (0 : ℝ) < d := by positivity
  have hdiv : 1 - (d : ℝ) / (m : ℝ) = (d : ℝ) / ((d : ℝ) + 1) := by
    simp only [m, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp; ring
  have hpow : (3 : ℝ)⁻¹ ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
    have hinv : (1 + (d : ℝ)⁻¹) ^ d ≤ 3 := by
      calc (1 + (d : ℝ)⁻¹) ^ d
          ≤ (Real.exp (d : ℝ)⁻¹) ^ d :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)⁻¹]) d
        _ = Real.exp ((d : ℝ) * (d : ℝ)⁻¹) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp 1 := by rw [mul_inv_cancel₀ hd'.ne']
        _ ≤ 3 := by
            have h6 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
            have hp6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
              calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 :=
                    pow_le_pow_left₀ (by norm_num) h6 6
                _ = Real.exp ((6 : ℕ) * (-(1 / 6 : ℝ))) := (Real.exp_nat_mul _ 6).symm
                _ = Real.exp (-1) := by norm_num
            have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
            have hprod1 : Real.exp (-1) * Real.exp 1 = 1 := by
              rw [← Real.exp_add]; norm_num
            have hm6 := mul_le_mul_of_nonneg_right hp6 hexp_pos.le
            rw [hprod1] at hm6
            linarith [hm6, show (1 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ 6 by norm_num]
    have hmul : (1 + (d : ℝ)⁻¹) * ((d : ℝ) / ((d : ℝ) + 1)) = 1 := by field_simp
    have hprod : (1 + (d : ℝ)⁻¹) ^ d * ((d : ℝ) / ((d : ℝ) + 1)) ^ d = 1 := by
      rw [← mul_pow, hmul, one_pow]
    have hpos : 0 < (1 + (d : ℝ)⁻¹) ^ d := by positivity
    rw [inv_le_iff_one_le_mul₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith [hinv, hprod, show 0 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ d by positivity]
  have hcast : (m : ℝ) * (3 * (2 : ℝ) ^ d) ≤ (n : ℝ) := by
    have : m * (3 * 2 ^ d) ≤ n := by
      calc m * (3 * 2 ^ d) = 3 * d * (d + 1) * 2 ^ d := by unfold m; ring
        _ ≤ n := hn
    exact_mod_cast this
  rw [hdiv]
  calc (m : ℝ) * volume.real K
      = (m : ℝ) * (3 * (2 : ℝ) ^ d) * ((3 : ℝ)⁻¹ * (((2 : ℝ)⁻¹) ^ d * volume.real K)) := by
          have h2 : (2 : ℝ) ^ d * ((2 : ℝ)⁻¹) ^ d = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
          calc (m : ℝ) * volume.real K
              = (m : ℝ) * ((3 * (3 : ℝ)⁻¹) * (((2 : ℝ) ^ d * ((2 : ℝ)⁻¹) ^ d) * volume.real K)) := by
                  rw [h2]; norm_num
            _ = _ := by ring
    _ ≤ (n : ℝ) * (((d : ℝ) / ((d : ℝ) + 1)) ^ d * volume.real (centralPart K)) := by
          refine mul_le_mul hcast
            (mul_le_mul hpow (milman_pajor hk hd) (by positivity) (by positivity))
            (by positivity) (by positivity)

theorem four_631 (K : Set (V 4)) (hk : IsConvexBody K) (n : ℕ) (hn : 631 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  have hh : (631 : ℝ) ≤ n := by exact_mod_cast hn
  apply (exact_iff _ hk n).mp
  apply adaptive_count hk (by decide) (m := 18) (r := 1601 / 500) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · apply by_milman_pajor hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num; linarith
  · left
    refine ⟨by decide, by_milman_pajor hk (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) ?_⟩
    norm_num; linarith

theorem five_2076 (K : Set (V 5)) (hk : IsConvexBody K) (n : ℕ) (hn : 2076 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  have hh : (2076 : ℝ) ≤ n := by exact_mod_cast hn
  apply (exact_iff _ hk n).mp
  apply adaptive_count hk (by decide) (m := 26) (r := 4345 / 1000) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · apply by_milman_pajor hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num; linarith
  · right
    refine ⟨by decide, by_milman_pajor hk (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) ?_⟩
    norm_num; linarith

theorem six_5825 (K : Set (V 6)) (hk : IsConvexBody K) (n : ℕ) (hn : 5825 ≤ n) :
    CompletelyMixable n (uniformOn K) := by
  have hh : (5825 : ℝ) ≤ n := by exact_mod_cast hn
  apply (exact_iff _ hk n).mp
  apply adaptive_count hk (by decide) (m := 38) (r := 25737 / 5000) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
  · apply by_milman_pajor hk (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    norm_num; linarith
  · left
    refine ⟨by decide, by_milman_pajor hk (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) ?_⟩
    norm_num; linarith

end Wang
