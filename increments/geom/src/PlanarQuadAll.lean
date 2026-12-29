import PlanarQuad

/-!
# Complete Mixability of Every Convex Quadrilateral for All `n ≥ 3`

This module completes the proof of Wang's Open Problem 5 for every convex
quadrilateral in `ℝ²` and **every** `n ≥ 3`, with zero computer certificates:

1. **Additive Semigroup Closure (`Exact.add`, `exact_of_345`)**:
   If a convex body `K ⊂ ℝ^d` satisfies `Exact 3 K`, `Exact 4 K`, and `Exact 5 K`,
   then `Exact n K` (and hence `CompletelyMixable n (uniformOn K)`) holds for
   every `n ≥ 3`.
2. **Large Reflected Triangle (`quad_dual_large_four`, `quad_dual_large_five`)**:
   Using Grunspan's additive triangle coupling (`tri_additive_avg`, 2 explicit
   3×3 barycentric matrices) and piecewise-affine exterior chord maps on
   `T = Δ(B, E, D)`, proves `Exact 4 (Q l m)` for `α ≥ 1/2` and `Exact 5 (Q l m)`
   for `α ≥ 1/5`.
3. **Small Reflected Triangle at `n = 4` (`quad_dual_small_four`)**:
   Proves `Exact 4 (Q l m)` for `0 ≤ β ≤ α ≤ 1/2` using auxiliary points
   `P = A + g`, `Q₀ = (F + g)/2`, 8 explicit 4-row tableaux, and two partitions
   of `Q l m`.
4. **Small Reflected Triangle at `n = 5` (`quad_dual_small_five`)**:
   Proves `Exact 5 (Q l m)` for `0 ≤ β ≤ α ≤ 1/5` using `S = 2g` and 4 cyclic
   5-row tableaux.
5. **Main Theorem (`convex_quadrilateral_all`)**:
   Every convex quadrilateral `K = conv {A, B, C, D} ⊂ ℝ²` is `n`-completely
   mixable for every `n ≥ 3`.
-/

noncomputable section
open MeasureTheory Set Filter Topology Wang Wang.Quad
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability

namespace Wang.Quad

private lemma det2_swap (p q x : Pt) : det2 p q x = -det2 q p x := by unfold det2; ring
private lemma det2_self_right (p q : Pt) : det2 p q q = 0 := by unfold det2; ring
private lemma det2_self_ends (p q : Pt) : det2 p q p = 0 := by unfold det2; ring

private lemma body_translate {d : ℕ} {K : Set (V d)} (hk : IsConvexBody K) (z : V d) :
    IsConvexBody ((fun x => z + x) '' K) := by
  refine ⟨hk.1.image (continuous_const.add continuous_id), hk.2.1.translate z, ?_⟩
  change (interior ((Homeomorph.addLeft z) '' K)).Nonempty
  rw [← Homeomorph.image_interior]
  exact hk.2.2.image _

private lemma body_translate_pt {K : Set Pt} (hk : Body K) (z : Pt) :
    Body ((fun x => z + x) '' K) := by
  refine ⟨hk.1.image (continuous_const.add continuous_id), hk.2.1.translate z, ?_⟩
  change (interior ((Homeomorph.addLeft z) '' K)).Nonempty
  rw [← Homeomorph.image_interior]
  exact hk.2.2.image _

private lemma translate_uniform {d : ℕ} {K : Set (V d)} (hk : IsConvexBody K) (z : V d) :
    (uniformOn K).map (fun x => z + x) = uniformOn ((fun x => z + x) '' K) := by
  have h := measurePreserving_add_left volume z
  have := uniformOn_probability hk
  have : IsProbabilityMeasure ((uniformOn K).map (fun x => z + x)) :=
    Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  have he : (volume.restrict K).map (fun x => z + x) =
      volume.restrict ((fun x => z + x) '' K) := by
    have hm := (hk.1.image (show Continuous (fun x => z + x) by fun_prop)).measurableSet
    have hh := Measure.restrict_map (μ := volume) h.measurable hm
    rw [h.map_eq, preimage_image_eq _ (add_right_injective z)] at hh
    exact hh.symm
  apply uniform_unique (a := (volume K)⁻¹)
  rw [uniformOn, Measure.map_smul, he]

private lemma translate_uniform_pt {K : Set Pt} (hk : Body K) (z : Pt) :
    (uniform (volume : Measure Pt) K).map (fun x => z + x) =
      uniform (volume : Measure Pt) ((fun x => z + x) '' K) := by
  have h := measurePreserving_add_left (volume : Measure Pt) z
  have := hk.prob (volume : Measure Pt)
  have : IsProbabilityMeasure ((uniform (volume : Measure Pt) K).map (fun x => z + x)) :=
    Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  have he : ((volume : Measure Pt).restrict K).map (fun x => z + x) =
      (volume : Measure Pt).restrict ((fun x => z + x) '' K) := by
    have hm := (hk.1.image (show Continuous (fun x : Pt => z + x) by fun_prop)).measurableSet
    have hh := Measure.restrict_map (μ := (volume : Measure Pt)) h.measurable hm
    rw [h.map_eq, preimage_image_eq _ (add_right_injective z)] at hh
    exact hh.symm
  apply uniform_unique (a := ((volume : Measure Pt) K)⁻¹)
  rw [uniform, Measure.map_smul, he]

/-! ## Section 1: Additive Closure of `Exact` and General `n`-Row Tableaux -/

/-- Product coupling: if `K` admits exact `n₁`- and `n₂`-copy couplings, then it
admits an exact `(n₁ + n₂)`-copy coupling. -/
theorem Exact.add {d n₁ n₂ : ℕ} {K : Set (V d)}
    (h₁ : Exact n₁ K) (h₂ : Exact n₂ K) :
    Exact (n₁ + n₂) K := by
  obtain ⟨π₁, hπ₁, hm₁, hs₁⟩ := h₁
  obtain ⟨π₂, hπ₂, hm₂, hs₂⟩ := h₂
  let app : (Fin n₁ → V d) × (Fin n₂ → V d) → (Fin (n₁ + n₂) → V d) :=
    fun p => Fin.append p.1 p.2
  have happ_meas : Measurable app := by
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.addCases (motive := fun j => Measurable (fun p : (Fin n₁ → V d) × (Fin n₂ → V d) => app p j))
      (fun j => ?_) (fun j => ?_) i
    · simp only [app, Fin.append_left]
      exact (measurable_pi_apply j).comp measurable_fst
    · simp only [app, Fin.append_right]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨(π₁.prod π₂).map app, Measure.isProbabilityMeasure_map happ_meas.aemeasurable, ?_, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) happ_meas]
    refine Fin.addCases (motive := fun j =>
        (π₁.prod π₂).map ((fun x : Fin (n₁ + n₂) → V d => x j) ∘ app) = uniformOn K)
      (fun j => ?_) (fun j => ?_) i
    · have heq : ((fun x : Fin (n₁ + n₂) → V d => x (Fin.castAdd n₂ j)) ∘ app) =
          (fun x : Fin n₁ → V d => x j) ∘ Prod.fst := by
        funext p; simp [app, Fin.append_left]
      rw [heq, ← Measure.map_map (measurable_pi_apply j) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, hm₁ j]
    · have heq : ((fun x : Fin (n₁ + n₂) → V d => x (Fin.natAdd n₁ j)) ∘ app) =
          (fun x : Fin n₂ → V d => x j) ∘ Prod.snd := by
        funext p; simp [app, Fin.append_right]
      rw [heq, ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, hm₂ j]
  · have hclosed : IsClosed {x : Fin (n₁ + n₂) → V d | ∑ i, x i = (n₁ + n₂) • ∫ y, y ∂uniformOn K} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    rw [ae_map_iff happ_meas.aemeasurable hclosed.measurableSet]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs₁,
      Measure.quasiMeasurePreserving_snd.ae hs₂] with p hp1 hp2
    change ∑ i, Fin.append p.1 p.2 i = (n₁ + n₂) • ∫ y, y ∂uniformOn K
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hp1, hp2, add_nsmul]

/-- Every integer `n ≥ 3` is a nonnegative combination of `3`, `4`, `5`, so
`Exact 3`, `Exact 4`, `Exact 5` imply `Exact n` for all `n ≥ 3`. -/
theorem exact_of_345 {d : ℕ} {K : Set (V d)}
    (h3 : Exact 3 K) (h4 : Exact 4 K) (h5 : Exact 5 K) {n : ℕ} (hn : 3 ≤ n) :
    Exact n K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3' : n = 3
    · subst h3'; exact h3
    by_cases h4' : n = 4
    · subst h4'; exact h4
    by_cases h5' : n = 5
    · subst h5'; exact h5
    have h6 : 6 ≤ n := by omega
    have heq : n = (n - 3) + 3 := by omega
    rw [heq]
    exact Exact.add (ih (n - 3) (by omega) (by omega)) h3

/-- Measurable version of `triInt_eq_setIntegral` (no continuity needed). -/
lemma triInt_eq_setIntegral_meas {h : Pt → ℝ} (hm : Measurable h) {p q r : Pt}
    (hd : det2 p q r ≠ 0) :
    triInt h p q r = ∫ x in tri p q r, h x := by
  let d := det2 p q r
  have hd' : d ≠ 0 := hd
  let eLin : Pt ≃ₗ[ℝ] Pt :=
    { toFun := fun s => (s.1 * (q.1 - p.1) + s.2 * (r.1 - p.1),
                         s.1 * (q.2 - p.2) + s.2 * (r.2 - p.2))
      map_add' := fun s t => by ext <;> simp <;> ring
      map_smul' := fun a s => by ext <;> simp <;> ring
      invFun := fun u => (((r.2 - p.2) * u.1 - (r.1 - p.1) * u.2) / d,
                          (-(q.2 - p.2) * u.1 + (q.1 - p.1) * u.2) / d)
      left_inv := fun ⟨s1, s2⟩ => by
        ext <;> dsimp only <;> field_simp [hd'] <;> dsimp only [d, det2] <;> ring
      right_inv := fun ⟨u1, u2⟩ => by
        ext <;> dsimp only <;> field_simp [hd'] <;> dsimp only [d, det2] <;> ring }
  let e : Pt ≃L[ℝ] Pt := eLin.toContinuousLinearEquiv
  have hA_eq : (fun s => p + e s) = triMap p q r := by
    funext s; ext <;> simp [triMap, e, eLin] <;> ring
  have hdet : LinearMap.det e.toLinearMap = det2 p q r := by
    rw [← LinearMap.det_toMatrix ptBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, ptBasis, ptEquiv, e, eLin, det2]; ring
  have hvol_e : (volume : Measure Pt).real (e '' stdTri) = |det2 p q r| * (2 : ℝ)⁻¹ := by
    rw [Measure.real, show (e : Pt → Pt) = e.toLinearMap from rfl,
      Measure.addHaar_image_linearMap (volume : Measure Pt) e.toLinearMap stdTri,
      hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real, stdTri_vol]
  have hvol_pos : (0 : ℝ) < (volume : Measure Pt).real (e '' stdTri) := by
    rw [hvol_e]; exact mul_pos (abs_pos.mpr hd) (by norm_num)
  have hlaw : (uniform (volume : Measure Pt) stdTri).map e =
      uniform (volume : Measure Pt) (e '' stdTri) :=
    uniform_image stdTri_body (volume : Measure Pt) (volume : Measure Pt) e
  have htrans : ∫ x in (fun s => p + e s) '' stdTri, h x =
      ∫ y in e '' stdTri, h (p + y) := by
    have : (fun s : Pt => p + e s) '' stdTri = (fun y => p + y) '' (e '' stdTri) := by
      ext x; simp [image_image]
    rw [this]
    exact (measurePreserving_add_left (volume : Measure Pt) p).setIntegral_image_emb
      (Homeomorph.addLeft p).measurableEmbedding h (e '' stdTri)
  have he_int : ∫ y, h (p + y) ∂uniform (volume : Measure Pt) (e '' stdTri) =
      ∫ s, h (p + e s) ∂uniform (volume : Measure Pt) stdTri := by
    have hgm : Measurable (fun y : Pt => h (p + y)) := hm.comp (measurable_const.add measurable_id)
    rw [← hlaw]
    exact integral_map (f := fun y : Pt => h (p + y))
      e.continuous.measurable.aemeasurable hgm.aestronglyMeasurable
  rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, smul_eq_mul,
    uniform, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, smul_eq_mul,
    hvol_e, stdTri_vol] at he_int
  have hpos_abs : |det2 p q r| ≠ 0 := abs_ne_zero.mpr hd
  have hcalc : ∫ y in e '' stdTri, h (p + y) = |det2 p q r| * ∫ s in stdTri, h (p + e s) := by
    have := congrArg ((|det2 p q r| * (2 : ℝ)⁻¹) * ·) he_int
    have hne : |det2 p q r| * (2 : ℝ)⁻¹ ≠ 0 := by rw [← hvol_e]; exact hvol_pos.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at this
    rw [this, ← mul_assoc]
    congr 1; field_simp [hpos_abs]
  rw [triInt, tri, ← hA_eq, htrans, hcalc]

/-- Measurable version of `triAvg_cyc`. -/
lemma triAvg_cyc_meas {h : Pt → ℝ} (hm : Measurable h) (P Q R : Pt) :
    triAvg h P Q R = triAvg h Q R P := by
  let e0Lin : Pt ≃ₗ[ℝ] Pt :=
    { toFun := fun s => (s.2, -s.1 - s.2)
      map_add' := fun s t => by ext <;> (simp; try ring)
      map_smul' := fun a s => by ext <;> (simp; try ring)
      invFun := fun u => (-u.1 - u.2, u.1)
      left_inv := fun s => by ext <;> (simp; try ring)
      right_inv := fun u => by ext <;> simp }
  let e0 : Pt ≃L[ℝ] Pt := e0Lin.toContinuousLinearEquiv
  let f : Pt → Pt := fun s => ((0 : ℝ), (1 : ℝ)) + e0 s
  have himg : ((fun y : Pt => ((0 : ℝ), (1 : ℝ)) + y) '' (e0 '' stdTri)) = stdTri := by
    rw [← image_comp]
    ext ⟨a, b⟩; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [e0, e0Lin, stdTri]; exact ⟨hy, by linarith, by linarith⟩
    · rintro ⟨ha, hb, hab⟩
      exact ⟨(1 - a - b, a), ⟨by linarith, ha, by linarith⟩, by ext <;> (simp [e0, e0Lin]; try ring)⟩
  have hlaw : (uniform (volume : Measure Pt) stdTri).map f =
      uniform (volume : Measure Pt) stdTri := by
    have : f = (fun y : Pt => ((0 : ℝ), (1 : ℝ)) + y) ∘ e0 := rfl
    rw [this, ← Measure.map_map (by fun_prop) e0.continuous.measurable,
      uniform_image stdTri_body (volume : Measure Pt) (volume : Measure Pt) e0,
      translate_uniform_pt (stdTri_body.image e0) ((0 : ℝ), (1 : ℝ)), himg]
  have hint : ∫ s, h (triMap Q R P s) ∂uniform (volume : Measure Pt) stdTri =
      ∫ s, h (triMap Q R P (f s)) ∂uniform (volume : Measure Pt) stdTri := by
    have hgm : Measurable (fun s : Pt => h (triMap Q R P s)) :=
      hm.comp (continuous_triMap Q R P).measurable
    conv_lhs => rw [← hlaw]
    exact integral_map (f := fun s : Pt => h (triMap Q R P s))
      (by fun_prop : Continuous f).measurable.aemeasurable hgm.aestronglyMeasurable
  have hpt : (fun s : Pt => h (triMap Q R P (f s))) = (fun s : Pt => h (triMap P Q R s)) := by
    funext s; congr 1; ext <;> simp [triMap, f, e0, e0Lin] <;> ring
  rw [hpt] at hint
  rw [uniform, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_inv, ← Measure.real, stdTri_vol, smul_eq_mul, smul_eq_mul, inv_inv] at hint
  unfold triAvg; exact hint.symm

lemma tri_int_meas {h : Pt → ℝ} (hm : Measurable h) {P Q R : Pt} (hP : 0 < det2 P Q R) :
    ∫ x in tri P Q R, h x = (det2 P Q R / 2) * triAvg h P Q R := by
  rw [← triInt_eq_setIntegral_meas hm hP.ne', triInt_eq_half_area_mul, abs_of_pos hP]

lemma part2_meas {h : Pt → ℝ} (hm : Measurable h)
    {S : Set Pt} {P₁ Q₁ R₁ P₂ Q₂ R₂ u v : Pt} (huv : u ≠ v)
    (h1 : 0 < det2 P₁ Q₁ R₁) (h2 : 0 < det2 P₂ Q₂ R₂)
    (heq : S = tri P₁ Q₁ R₁ ∪ tri P₂ Q₂ R₂)
    (hi1 : IntegrableOn h (tri P₁ Q₁ R₁)) (hi2 : IntegrableOn h (tri P₂ Q₂ R₂))
    (hsep : ∀ x, x ∈ tri P₁ Q₁ R₁ → x ∈ tri P₂ Q₂ R₂ → det2 u v x = 0) :
    ∫ x in S, h x = (det2 P₁ Q₁ R₁ / 2) * triAvg h P₁ Q₁ R₁ +
                      (det2 P₂ Q₂ R₂ / 2) * triAvg h P₂ Q₂ R₂ := by
  rw [heq, setIntegral_union₀ (tri_ae_disjoint huv h1 h2 hsep)
    (tri_measurable _ _ _).nullMeasurableSet hi1 hi2,
    tri_int_meas hm h1, tri_int_meas hm h2]

lemma part2_cont {h : Pt → ℝ} (hh : Continuous h)
    {S : Set Pt} {P₁ Q₁ R₁ P₂ Q₂ R₂ u v : Pt} (huv : u ≠ v)
    (h1 : 0 < det2 P₁ Q₁ R₁) (h2 : 0 < det2 P₂ Q₂ R₂)
    (heq : S = tri P₁ Q₁ R₁ ∪ tri P₂ Q₂ R₂)
    (hsep : ∀ x, x ∈ tri P₁ Q₁ R₁ → x ∈ tri P₂ Q₂ R₂ → det2 u v x = 0) :
    ∫ x in S, h x = (det2 P₁ Q₁ R₁ / 2) * triAvg h P₁ Q₁ R₁ +
                      (det2 P₂ Q₂ R₂ / 2) * triAvg h P₂ Q₂ R₂ :=
  part2_meas hh.measurable huv h1 h2 heq
    (hh.continuousOn.integrableOn_compact (tri_compact _ _ _))
    (hh.continuousOn.integrableOn_compact (tri_compact _ _ _)) hsep

/-- Splitting a triangle along a point `M = (1 - s) • Q + s • R` on edge `QR`. -/
lemma tri_split_edge {f : Pt → ℝ} (hm : Measurable f) {P Q R : Pt}
    (hpos : 0 < det2 P Q R) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hint : IntegrableOn f (tri P Q R)) :
    let M : Pt := (1 - s) • Q + s • R
    triAvg f P Q R = s * triAvg f P Q M + (1 - s) * triAvg f P M R := by
  intro M
  have d1 : det2 P Q M = s * det2 P Q R := by dsimp only [M, det2]; simp; ring
  have d2 : det2 P M R = (1 - s) * det2 P Q R := by dsimp only [M, det2]; simp; ring
  have h1 : 0 < det2 P Q M := by rw [d1]; positivity
  have h2 : 0 < det2 P M R := by rw [d2]; nlinarith
  have hM_mem : M ∈ tri P Q R :=
    tri_convex P Q R (tri_vertex_mem P Q R).2.1 (tri_vertex_mem P Q R).2.2
      (by linarith) hs0.le (by ring)
  have hPM_ne : P ≠ M := by
    intro he; rw [he] at h1; simp [det2] at h1
  have hsub1 : tri P Q M ⊆ tri P Q R :=
    fun x hx => tri_subset_quad (tri_convex P Q R) (tri_vertex_mem P Q R).1
      (tri_vertex_mem P Q R).2.1 hM_mem hx
  have hsub2 : tri P M R ⊆ tri P Q R :=
    fun x hx => tri_subset_quad (tri_convex P Q R) (tri_vertex_mem P Q R).1
      hM_mem (tri_vertex_mem P Q R).2.2 hx
  have heq : tri P Q R = tri P Q M ∪ tri P M R := by
    ext x; constructor
    · intro hx
      obtain ⟨hPQ, hQR, hRP⟩ := (tri_mem_iff_det hpos).mp hx
      have hQM : det2 Q M x = s * det2 Q R x := by dsimp only [M, det2]; simp; ring
      have hMR : det2 M R x = (1 - s) * det2 Q R x := by dsimp only [M, det2]; simp; ring
      by_cases hPM : 0 ≤ det2 P M x
      · right; exact (tri_mem_iff_det h2).mpr ⟨hPM, by rw [hMR]; nlinarith, hRP⟩
      · left; exact (tri_mem_iff_det h1).mpr ⟨hPQ, by rw [hQM]; nlinarith,
          by have : det2 M P x = -det2 P M x := by unfold det2; ring
             linarith⟩
    · rintro (hx | hx)
      · exact hsub1 hx
      · exact hsub2 hx
  have hsp := part2_meas hm hPM_ne h1 h2 heq (hint.mono_set hsub1) (hint.mono_set hsub2)
    (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det h1).mp hx1).2.2
      have a2 := ((tri_mem_iff_det h2).mp hx2).1
      have hneg : det2 M P x = -det2 P M x := by unfold det2; ring
      linarith)
  rw [tri_int_meas hm hpos, d1, d2] at hsp
  have hne : det2 P Q R ≠ 0 := hpos.ne'
  nlinarith

/-- Barycentric 3-sector partition of a triangle around its centroid `g = (u + v + w) / 3`. -/
lemma tri_bary_split {f : Pt → ℝ} (hm : Measurable f) {u v w : Pt}
    (hpos : 0 < det2 u v w) (hint : IntegrableOn f (tri u v w)) :
    let g : Pt := ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w)
    triAvg f u v w = (triAvg f g u v + triAvg f g v w + triAvg f g w u) / 3 := by
  intro g
  let M : Pt := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w
  have hM_eq : M = (1 - (1 / 2 : ℝ)) • v + (1 / 2 : ℝ) • w := by simp [M]; norm_num
  have hsp1 := tri_split_edge hm hpos (s := 1 / 2) (by norm_num) (by norm_num) hint
  rw [← hM_eq] at hsp1
  have d1 : det2 u v M = (1 / 2) * det2 u v w := by dsimp only [M, det2]; simp; ring
  have d2 : det2 u M w = (1 / 2) * det2 u v w := by dsimp only [M, det2]; simp; ring
  have h1 : 0 < det2 u v M := by rw [d1]; positivity
  have h2 : 0 < det2 u M w := by rw [d2]; positivity
  have hM_mem : M ∈ tri u v w :=
    tri_convex u v w (tri_vertex_mem u v w).2.1 (tri_vertex_mem u v w).2.2
      (by norm_num) (by norm_num) (by norm_num)
  have hsub1 : tri u v M ⊆ tri u v w :=
    fun x hx => tri_subset_quad (tri_convex u v w) (tri_vertex_mem u v w).1
      (tri_vertex_mem u v w).2.1 hM_mem hx
  have hsub2 : tri u M w ⊆ tri u v w :=
    fun x hx => tri_subset_quad (tri_convex u v w) (tri_vertex_mem u v w).1
      hM_mem (tri_vertex_mem u v w).2.2 hx
  -- Split `tri v M u` along `g = (1/3) u + (2/3) M`
  have d1' : det2 v M u = det2 u v M := by unfold det2; ring
  have h1' : 0 < det2 v M u := by rw [d1']; exact h1
  have heq_sub1 : tri v M u = tri u v M := by
    ext x; rw [tri_mem_iff_det h1', tri_mem_iff_det h1]; tauto
  have hg1 : g = (1 - (1 / 3 : ℝ)) • M + (1 / 3 : ℝ) • u := by
    ext <;> simp [g, M] <;> ring
  have hsp2 := tri_split_edge hm h1' (s := 1 / 3) (by norm_num) (by norm_num)
    (by rw [heq_sub1]; exact hint.mono_set hsub1)
  rw [← hg1] at hsp2
  -- Split `tri w u M` along `g = (2/3) M + (1/3) u`
  have d2' : det2 w u M = det2 u M w := by unfold det2; ring
  have h2' : 0 < det2 w u M := by rw [d2']; exact h2
  have heq_sub2 : tri w u M = tri u M w := by
    ext x; rw [tri_mem_iff_det h2', tri_mem_iff_det h2]; tauto
  have hg2 : g = (1 - (2 / 3 : ℝ)) • u + (2 / 3 : ℝ) • M := by
    ext <;> simp [g, M] <;> ring
  have hsp3 := tri_split_edge hm h2' (s := 2 / 3) (by norm_num) (by norm_num)
    (by rw [heq_sub2]; exact hint.mono_set hsub2)
  rw [← hg2] at hsp3
  -- Split `tri g v w` along `M = (1/2) v + (1/2) w`
  have dvw : det2 g v w = (1 / 3) * det2 u v w := by dsimp only [g, det2]; simp; ring
  have hvw : 0 < det2 g v w := by rw [dvw]; positivity
  have hg_mem : g ∈ tri u v w := by
    have : g = triMap u v w (1 / 3, 1 / 3) := by
      ext <;> (simp only [g, triMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    exact ⟨(1 / 3, 1 / 3), ⟨by norm_num, by norm_num, by norm_num⟩, this.symm⟩
  have hsubvw : tri g v w ⊆ tri u v w :=
    fun x hx => tri_subset_quad (tri_convex u v w) hg_mem
      (tri_vertex_mem u v w).2.1 (tri_vertex_mem u v w).2.2 hx
  have hsp4 := tri_split_edge hm hvw (s := 1 / 2) (by norm_num) (by norm_num) (hint.mono_set hsubvw)
  rw [← hM_eq] at hsp4
  -- Normalize all `triAvg` vertex orders
  have e1 : triAvg f u v M = triAvg f v M u := triAvg_cyc_meas hm u v M
  have e2 : triAvg f u M w = triAvg f w u M := by rw [triAvg_cyc_meas hm u M w, triAvg_cyc_meas hm M w u]
  have e3 : triAvg f v M g = triAvg f g v M := by rw [triAvg_cyc_meas hm v M g, triAvg_cyc_meas hm M g v]
  have e4 : triAvg f v g u = triAvg f g u v := triAvg_cyc_meas hm v g u
  have e5 : triAvg f w u g = triAvg f g w u := by rw [triAvg_cyc_meas hm w u g, triAvg_cyc_meas hm u g w]
  have e6 : triAvg f w g M = triAvg f g M w := triAvg_cyc_meas hm w g M
  linarith

/-- General `n`-row triangle tableau inequality for continuous `h`. -/
lemma triAvg_tableau_n {n : ℕ} {K : Set Pt} {g : Pt} {h : Pt → ℝ}
    (hK : Convex ℝ K) (hh : Continuous h)
    (hH : ∀ x : Fin n → Pt, (∀ i, x i ∈ K) → (∑ i, x i) = (n : ℝ) • g → 0 ≤ ∑ i, h (x i))
    (X Y Z : Fin n → Pt)
    (hm : ∀ i, X i ∈ K ∧ Y i ∈ K ∧ Z i ∈ K)
    (hcX : ∑ i, X i = (n : ℝ) • g)
    (hcY : ∑ i, Y i = (n : ℝ) • g)
    (hcZ : ∑ i, Z i = (n : ℝ) • g) :
    0 ≤ ∑ i, triAvg h (X i) (Y i) (Z i) := by
  have hmem (i : Fin n) {s : Pt} (hs : s ∈ stdTri) : triMap (X i) (Y i) (Z i) s ∈ K := by
    let w : Fin 3 → ℝ := ![1 - s.1 - s.2, s.1, s.2]
    let v : Fin 3 → Pt := ![X i, Y i, Z i]
    have hw (j : Fin 3) : 0 ≤ w j := by
      fin_cases j <;> simp [w] <;> linarith [hs.1, hs.2.1, hs.2.2]
    have hw1 : ∑ j, w j = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hv (j : Fin 3) : v j ∈ K := by
      fin_cases j
      · exact (hm i).1
      · exact (hm i).2.1
      · exact (hm i).2.2
    have heq : ∑ j, w j • v j = triMap (X i) (Y i) (Z i) s := by
      simp [w, v, triMap, Fin.sum_univ_three]
    rw [← heq]
    exact hK.sum_mem (fun j _ => hw j) hw1 (fun j _ => hv j)
  have hi (i : Fin n) : IntegrableOn (fun s => h (triMap (X i) (Y i) (Z i) s)) stdTri :=
    (hh.comp (continuous_triMap (X i) (Y i) (Z i))).continuousOn.integrableOn_compact stdTri_compact
  have hpt (s : Pt) (hs : s ∈ stdTri) :
      0 ≤ ∑ i, h (triMap (X i) (Y i) (Z i) s) := by
    apply hH (fun i => triMap (X i) (Y i) (Z i) s) (fun i => hmem i hs)
    have hX1 := congrArg Prod.fst hcX; have hX2 := congrArg Prod.snd hcX
    have hY1 := congrArg Prod.fst hcY; have hY2 := congrArg Prod.snd hcY
    have hZ1 := congrArg Prod.fst hcZ; have hZ2 := congrArg Prod.snd hcZ
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hX1 hX2 hY1 hY2 hZ1 hZ2
    ext
    · simp only [triMap, Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination (1 - s.1 - s.2) * hX1 + s.1 * hY1 + s.2 * hZ1
    · simp only [triMap, Prod.snd_sum, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination (1 - s.1 - s.2) * hX2 + s.1 * hY2 + s.2 * hZ2
  have hint := setIntegral_nonneg (μ := (volume : Measure Pt)) stdTri_compact.measurableSet hpt
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)] at hint
  unfold triAvg
  rw [← Finset.mul_sum]
  exact mul_nonneg (by norm_num) hint

/-! ## Section 2: Additive Triangle Coupling (`lem:add`) and `prop:large` -/

/-- Grunspan's additive triangle coupling in pure integral form: for any triangle
`T = tri u₀ v₀ w₀` with centroid `g = (u₀ + v₀ + w₀) / 3` and any measurable
integrable `F₁, F₂, F₃` satisfying `0 ≤ F₁ x + F₂ y + F₃ z` whenever
`x, y, z ∈ T` and `x + y = z + g`, the sum of triangle averages is nonnegative. -/
lemma tri_additive_avg {u₀ v₀ w₀ : Pt} (hpos : 0 < det2 u₀ v₀ w₀)
    {F₁ F₂ F₃ : Pt → ℝ} (hm1 : Measurable F₁) (hm2 : Measurable F₂) (hm3 : Measurable F₃)
    (hi1 : IntegrableOn F₁ (tri u₀ v₀ w₀)) (hi2 : IntegrableOn F₂ (tri u₀ v₀ w₀))
    (hi3 : IntegrableOn F₃ (tri u₀ v₀ w₀))
    (hpt : ∀ x ∈ tri u₀ v₀ w₀, ∀ y ∈ tri u₀ v₀ w₀, ∀ z ∈ tri u₀ v₀ w₀,
      x + y = z + ((1 / 3 : ℝ) • u₀ + (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • w₀) →
      0 ≤ F₁ x + F₂ y + F₃ z) :
    0 ≤ triAvg F₁ u₀ v₀ w₀ + triAvg F₂ u₀ v₀ w₀ + triAvg F₃ u₀ v₀ w₀ := by
  let g : Pt := (1 / 3 : ℝ) • u₀ + (1 / 3 : ℝ) • v₀ + (1 / 3 : ℝ) • w₀
  let p : Pt → Pt → ℝ → Pt := fun a b s => (1 - s) • a + s • b
  have hg_mem : g ∈ tri u₀ v₀ w₀ := by
    have : g = triMap u₀ v₀ w₀ (1 / 3, 1 / 3) := by
      ext <;> (simp only [g, triMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    exact ⟨(1 / 3, 1 / 3), ⟨by norm_num, by norm_num, by norm_num⟩, this.symm⟩
  have hconv := tri_convex u₀ v₀ w₀
  -- Integrability of pullback along any non-degenerate subtriangle of `T`.
  have hpull {F : Pt → ℝ} (hFm : Measurable F) (hFi : IntegrableOn F (tri u₀ v₀ w₀))
      {A B C : Pt} (hA : A ∈ tri u₀ v₀ w₀) (hB : B ∈ tri u₀ v₀ w₀) (hC : C ∈ tri u₀ v₀ w₀)
      (hd : det2 A B C ≠ 0) :
      IntegrableOn (fun s => F (triMap A B C s)) stdTri := by
    have hsub : tri A B C ⊆ tri u₀ v₀ w₀ := fun x hx => tri_subset_quad hconv hA hB hC hx
    have hFi' : IntegrableOn F (tri A B C) := hFi.mono_set hsub
    let d := det2 A B C
    have hd' : d ≠ 0 := hd
    let eLin : Pt ≃ₗ[ℝ] Pt :=
      { toFun := fun s => (s.1 * (B.1 - A.1) + s.2 * (C.1 - A.1),
                           s.1 * (B.2 - A.2) + s.2 * (C.2 - A.2))
        map_add' := fun s t => by ext <;> simp <;> ring
        map_smul' := fun a s => by ext <;> simp <;> ring
        invFun := fun u => (((C.2 - A.2) * u.1 - (C.1 - A.1) * u.2) / d,
                            (-(B.2 - A.2) * u.1 + (B.1 - A.1) * u.2) / d)
        left_inv := fun ⟨s1, s2⟩ => by ext <;> dsimp only <;> field_simp [hd'] <;> dsimp only [d, det2] <;> ring
        right_inv := fun ⟨u1, u2⟩ => by ext <;> dsimp only <;> field_simp [hd'] <;> dsimp only [d, det2] <;> ring }
    let e : Pt ≃L[ℝ] Pt := eLin.toContinuousLinearEquiv
    have hA_eq : (fun s => A + e s) = triMap A B C := by
      funext s; ext <;> simp [triMap, e, eLin] <;> ring
    have hlaw : (uniform (volume : Measure Pt) stdTri).map (fun s => A + e s) =
        uniform (volume : Measure Pt) (tri A B C) := by
      have : (fun s : Pt => A + e s) = (fun y => A + y) ∘ e := rfl
      rw [this, ← Measure.map_map (by fun_prop) e.continuous.measurable,
        uniform_image stdTri_body (volume : Measure Pt) (volume : Measure Pt) e,
        translate_uniform_pt (stdTri_body.image e) A]
      congr 1; rw [tri, ← hA_eq, image_image]
    have hvol_pos : (volume : Measure Pt) (tri A B C) ≠ 0 := by
      have hb : Body (tri A B C) := by
        have := body_translate_pt (stdTri_body.image e) A
        rwa [show (fun y => A + y) '' (e '' stdTri) = tri A B C by rw [tri, ← hA_eq, image_image]] at this
      have := hb.prob (volume : Measure Pt)
      intro he; have := measure_univ (μ := uniform (volume : Measure Pt) (tri A B C))
      rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, he, mul_zero] at this
      exact zero_ne_one this
    have hint_u : Integrable F (uniform (volume : Measure Pt) (tri A B C)) := by
      rw [uniform]; exact hFi'.smul_measure (ENNReal.inv_ne_top.mpr hvol_pos)
    rw [← hlaw] at hint_u
    have hint_s := (integrable_map_measure hFm.aestronglyMeasurable
      (by fun_prop : Continuous fun s => A + e s).measurable.aemeasurable).mp hint_u
    rw [hA_eq, uniform] at hint_s
    have hne_std : (volume : Measure Pt) stdTri ≠ 0 := by
      intro h0; have : (volume : Measure Pt).real stdTri = 0 := by simp [Measure.real, h0]
      rw [stdTri_vol] at this; norm_num at this
    have hinv_pos : ((volume : Measure Pt) stdTri)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr stdTri_compact.measure_lt_top.ne
    have hback := hint_s.smul_measure (c := (volume : Measure Pt) stdTri) stdTri_compact.measure_lt_top.ne
    rwa [smul_smul, ENNReal.mul_inv_cancel hne_std stdTri_compact.measure_lt_top.ne, one_smul] at hback
  -- Core inequality for a single triple of subtriangles summing pointwise to `X + Y = Z + g`.
  have hmat {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ : Pt}
      (hmA : A₁ ∈ tri u₀ v₀ w₀ ∧ B₁ ∈ tri u₀ v₀ w₀ ∧ C₁ ∈ tri u₀ v₀ w₀)
      (hmB : A₂ ∈ tri u₀ v₀ w₀ ∧ B₂ ∈ tri u₀ v₀ w₀ ∧ C₂ ∈ tri u₀ v₀ w₀)
      (hmC : A₃ ∈ tri u₀ v₀ w₀ ∧ B₃ ∈ tri u₀ v₀ w₀ ∧ C₃ ∈ tri u₀ v₀ w₀)
      (hd1 : det2 A₁ B₁ C₁ ≠ 0) (hd2 : det2 A₂ B₂ C₂ ≠ 0) (hd3 : det2 A₃ B₃ C₃ ≠ 0)
      (hcol1 : A₁ + A₂ = A₃ + g) (hcol2 : B₁ + B₂ = B₃ + g) (hcol3 : C₁ + C₂ = C₃ + g) :
      0 ≤ triAvg F₁ A₁ B₁ C₁ + triAvg F₂ A₂ B₂ C₂ + triAvg F₃ A₃ B₃ C₃ := by
    have hpt_s (s : Pt) (hs : s ∈ stdTri) :
        0 ≤ F₁ (triMap A₁ B₁ C₁ s) + F₂ (triMap A₂ B₂ C₂ s) + F₃ (triMap A₃ B₃ C₃ s) := by
      have h1 : triMap A₁ B₁ C₁ s ∈ tri u₀ v₀ w₀ :=
        tri_subset_quad hconv hmA.1 hmA.2.1 hmA.2.2 ⟨s, hs, rfl⟩
      have h2 : triMap A₂ B₂ C₂ s ∈ tri u₀ v₀ w₀ :=
        tri_subset_quad hconv hmB.1 hmB.2.1 hmB.2.2 ⟨s, hs, rfl⟩
      have h3 : triMap A₃ B₃ C₃ s ∈ tri u₀ v₀ w₀ :=
        tri_subset_quad hconv hmC.1 hmC.2.1 hmC.2.2 ⟨s, hs, rfl⟩
      refine hpt _ h1 _ h2 _ h3 ?_
      have c1x := congrArg Prod.fst hcol1; have c1y := congrArg Prod.snd hcol1
      have c2x := congrArg Prod.fst hcol2; have c2y := congrArg Prod.snd hcol2
      have c3x := congrArg Prod.fst hcol3; have c3y := congrArg Prod.snd hcol3
      simp only [g, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at c1x c1y c2x c2y c3x c3y
      ext <;> simp only [triMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination (1 - s.1 - s.2) * c1x + s.1 * c2x + s.2 * c3x
      · linear_combination (1 - s.1 - s.2) * c1y + s.1 * c2y + s.2 * c3y
    have i1 := hpull hm1 hi1 hmA.1 hmA.2.1 hmA.2.2 hd1
    have i2 := hpull hm2 hi2 hmB.1 hmB.2.1 hmB.2.2 hd2
    have i3 := hpull hm3 hi3 hmC.1 hmC.2.1 hmC.2.2 hd3
    have i12 : IntegrableOn (fun s => F₁ (triMap A₁ B₁ C₁ s) + F₂ (triMap A₂ B₂ C₂ s)) stdTri := i1.add i2
    have hint := setIntegral_nonneg (μ := (volume : Measure Pt)) stdTri_compact.measurableSet hpt_s
    rw [integral_add i12 i3, integral_add i1 i2] at hint
    unfold triAvg; linarith
  -- Apply both matrices (and X ↔ Y swaps) to an arbitrary permutation `(u, v, w)` of `(u₀, v₀, w₀)`.
  have hperm (u v w : Pt) (hu : u ∈ tri u₀ v₀ w₀) (hv : v ∈ tri u₀ v₀ w₀) (hw : w ∈ tri u₀ v₀ w₀)
      (hg' : (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w = g)
      (hd_uvw : det2 u v w ≠ 0) :
      0 ≤ ((1 / 3 : ℝ) * triAvg F₁ g w (p w v (1 / 3)) + (1 / 3 : ℝ) * triAvg F₁ g v (p v u (2 / 3)) +
           (1 / 6 : ℝ) * triAvg F₁ g w (p w v (2 / 3)) + (1 / 6 : ℝ) * triAvg F₁ g u (p u v (2 / 3))) +
          ((1 / 3 : ℝ) * triAvg F₂ g w (p w v (1 / 3)) + (1 / 3 : ℝ) * triAvg F₂ g v (p v u (2 / 3)) +
           (1 / 6 : ℝ) * triAvg F₂ g w (p w v (2 / 3)) + (1 / 6 : ℝ) * triAvg F₂ g u (p u v (2 / 3))) +
          ((2 / 3 : ℝ) * triAvg F₃ g v w + (1 / 3 : ℝ) * triAvg F₃ u v w) := by
    have hp1 : p w v (1 / 3) ∈ tri u₀ v₀ w₀ := hconv hw hv (by norm_num) (by norm_num) (by norm_num)
    have hp2 : p v u (2 / 3) ∈ tri u₀ v₀ w₀ := hconv hv hu (by norm_num) (by norm_num) (by norm_num)
    have hp3 : p w v (2 / 3) ∈ tri u₀ v₀ w₀ := hconv hw hv (by norm_num) (by norm_num) (by norm_num)
    have hp4 : p u v (2 / 3) ∈ tri u₀ v₀ w₀ := hconv hu hv (by norm_num) (by norm_num) (by norm_num)
    have hgu := congrArg Prod.fst hg'; have hgv := congrArg Prod.snd hg'
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hgu hgv
    have d_wv1 : det2 w (p w v (1 / 3)) g ≠ 0 := by
      have : det2 w (p w v (1 / 3)) g = -(1 / 9 : ℝ) * det2 u v w := by
        simp only [p, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← hgu, ← hgv]; ring
      rw [this]; exact mul_ne_zero (by norm_num) hd_uvw
    have d_vu2 : det2 g (p v u (2 / 3)) v ≠ 0 := by
      have : det2 g (p v u (2 / 3)) v = (2 / 9 : ℝ) * det2 u v w := by
        simp only [p, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← hgu, ← hgv]; ring
      rw [this]; exact mul_ne_zero (by norm_num) hd_uvw
    have d_wgv : det2 w g v ≠ 0 := by
      have : det2 w g v = (1 / 3 : ℝ) * det2 u v w := by
        dsimp only [det2]; rw [← hgu, ← hgv]; ring
      rw [this]; exact mul_ne_zero (by norm_num) hd_uvw
    have d_wv2 : det2 w (p w v (2 / 3)) g ≠ 0 := by
      have : det2 w (p w v (2 / 3)) g = -(2 / 9 : ℝ) * det2 u v w := by
        simp only [p, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← hgu, ← hgv]; ring
      rw [this]; exact mul_ne_zero (by norm_num) hd_uvw
    have d_uv2 : det2 g (p u v (2 / 3)) u ≠ 0 := by
      have : det2 g (p u v (2 / 3)) u = -(2 / 9 : ℝ) * det2 u v w := by
        simp only [p, det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← hgu, ← hgv]; ring
      rw [this]; exact mul_ne_zero (by norm_num) hd_uvw
    have d_wvu : det2 w v u ≠ 0 := by
      have : det2 w v u = -det2 u v w := by unfold det2; ring
      rw [this]; exact neg_ne_zero.mpr hd_uvw
    have hc12 : p w v (1 / 3) + p v u (2 / 3) = g + g := by
      ext <;> simp [p] <;> linarith
    have hc22 : p w v (2 / 3) + p u v (2 / 3) = v + g := by
      ext <;> simp [p] <;> linarith
    have m1a := hmat ⟨hw, hp1, hg_mem⟩ ⟨hg_mem, hp2, hv⟩ ⟨hw, hg_mem, hv⟩
      d_wv1 d_vu2 d_wgv (by abel) hc12 (by abel)
    have m1b := hmat ⟨hg_mem, hp2, hv⟩ ⟨hw, hp1, hg_mem⟩ ⟨hw, hg_mem, hv⟩
      d_vu2 d_wv1 d_wgv (by abel) (by rw [add_comm]; exact hc12) (by abel)
    have m2a := hmat ⟨hw, hp3, hg_mem⟩ ⟨hg_mem, hp4, hu⟩ ⟨hw, hv, hu⟩
      d_wv2 d_uv2 d_wvu (by abel) hc22 (by abel)
    have m2b := hmat ⟨hg_mem, hp4, hu⟩ ⟨hw, hp3, hg_mem⟩ ⟨hw, hv, hu⟩
      d_uv2 d_wv2 d_wvu (by abel) (by rw [add_comm]; exact hc22) (by abel)
    -- Reorder vertices to canonical `(g, a, p a b s)`
    have rw1 (F : Pt → ℝ) (hFm : Measurable F) :
        triAvg F w (p w v (1 / 3)) g = triAvg F g w (p w v (1 / 3)) := by
      rw [triAvg_cyc_meas hFm, triAvg_cyc_meas hFm]
    have rw2 (F : Pt → ℝ) :
        triAvg F g (p v u (2 / 3)) v = triAvg F g v (p v u (2 / 3)) := triAvg_swap _ _ _
    have rw3 (F : Pt → ℝ) (hFm : Measurable F) :
        triAvg F w (p w v (2 / 3)) g = triAvg F g w (p w v (2 / 3)) := by
      rw [triAvg_cyc_meas hFm, triAvg_cyc_meas hFm]
    have rw4 (F : Pt → ℝ) :
        triAvg F g (p u v (2 / 3)) u = triAvg F g u (p u v (2 / 3)) := triAvg_swap _ _ _
    have rw5 : triAvg F₃ w g v = triAvg F₃ g v w := triAvg_cyc_meas hm3 _ _ _
    have rw6 : triAvg F₃ w v u = triAvg F₃ u v w := by
      rw [triAvg_swap, triAvg_cyc_meas hm3]
    rw [rw1 F₁ hm1, rw2 F₂, rw5] at m1a
    rw [rw2 F₁, rw1 F₂ hm2, rw5] at m1b
    rw [rw3 F₁ hm1, rw4 F₂, rw6] at m2a
    rw [rw4 F₁, rw3 F₂ hm2, rw6] at m2b
    linarith
  -- Sum `hperm` over the 6 permutations of `(u₀, v₀, w₀)`.
  have hu₀ := (tri_vertex_mem u₀ v₀ w₀).1
  have hv₀ := (tri_vertex_mem u₀ v₀ w₀).2.1
  have hw₀ := (tri_vertex_mem u₀ v₀ w₀).2.2
  have hd_neg : det2 u₀ w₀ v₀ ≠ 0 := by rw [show det2 u₀ w₀ v₀ = -det2 u₀ v₀ w₀ by unfold det2; ring]; exact neg_ne_zero.mpr hpos.ne'
  have hd_cyc1 : det2 v₀ w₀ u₀ ≠ 0 := by rw [show det2 v₀ w₀ u₀ = det2 u₀ v₀ w₀ by unfold det2; ring]; exact hpos.ne'
  have hd_cyc2 : det2 w₀ u₀ v₀ ≠ 0 := by rw [show det2 w₀ u₀ v₀ = det2 u₀ v₀ w₀ by unfold det2; ring]; exact hpos.ne'
  have hd_sw1 : det2 v₀ u₀ w₀ ≠ 0 := by rw [show det2 v₀ u₀ w₀ = -det2 u₀ v₀ w₀ by unfold det2; ring]; exact neg_ne_zero.mpr hpos.ne'
  have hd_sw2 : det2 w₀ v₀ u₀ ≠ 0 := by rw [show det2 w₀ v₀ u₀ = -det2 u₀ v₀ w₀ by unfold det2; ring]; exact neg_ne_zero.mpr hpos.ne'
  have p1 := hperm u₀ v₀ w₀ hu₀ hv₀ hw₀ rfl hpos.ne'
  have p2 := hperm v₀ w₀ u₀ hv₀ hw₀ hu₀ (by dsimp only [g]; abel) hd_cyc1
  have p3 := hperm w₀ u₀ v₀ hw₀ hu₀ hv₀ (by dsimp only [g]; abel) hd_cyc2
  have p4 := hperm u₀ w₀ v₀ hu₀ hw₀ hv₀ (by dsimp only [g]; abel) hd_neg
  have p5 := hperm v₀ u₀ w₀ hv₀ hu₀ hw₀ (by dsimp only [g]; abel) hd_sw1
  have p6 := hperm w₀ v₀ u₀ hw₀ hv₀ hu₀ (by dsimp only [g]; abel) hd_sw2
  -- Sector-collapse identity for any measurable `F` integrable on `tri u₀ v₀ w₀`:
  have hcollapse {F : Pt → ℝ} (hFm : Measurable F) (hFi : IntegrableOn F (tri u₀ v₀ w₀)) :
      ((1 / 3 : ℝ) * (triAvg F g u₀ (p u₀ v₀ (1 / 3)) + triAvg F g v₀ (p v₀ u₀ (1 / 3)) +
                      triAvg F g v₀ (p v₀ w₀ (1 / 3)) + triAvg F g w₀ (p w₀ v₀ (1 / 3)) +
                      triAvg F g w₀ (p w₀ u₀ (1 / 3)) + triAvg F g u₀ (p u₀ w₀ (1 / 3))) +
       (2 / 3 : ℝ) * (triAvg F g u₀ (p u₀ v₀ (2 / 3)) + triAvg F g v₀ (p v₀ u₀ (2 / 3)) +
                      triAvg F g v₀ (p v₀ w₀ (2 / 3)) + triAvg F g w₀ (p w₀ v₀ (2 / 3)) +
                      triAvg F g w₀ (p w₀ u₀ (2 / 3)) + triAvg F g u₀ (p u₀ w₀ (2 / 3)))) =
      6 * triAvg F u₀ v₀ w₀ := by
    have hsec (a b : Pt) (ha : a ∈ tri u₀ v₀ w₀) (hb : b ∈ tri u₀ v₀ w₀) (hdab : 0 < det2 g a b) :
        (1 / 3 : ℝ) * triAvg F g a (p a b (1 / 3)) + (2 / 3 : ℝ) * triAvg F g b (p b a (2 / 3)) =
          triAvg F g a b ∧
        (1 / 3 : ℝ) * triAvg F g b (p b a (1 / 3)) + (2 / 3 : ℝ) * triAvg F g a (p a b (2 / 3)) =
          triAvg F g a b := by
      have hsub : tri g a b ⊆ tri u₀ v₀ w₀ := fun x hx => tri_subset_quad hconv hg_mem ha hb hx
      have hs1 := tri_split_edge hFm hdab (s := 1 / 3) (by norm_num) (by norm_num) (hFi.mono_set hsub)
      have hs2 := tri_split_edge hFm hdab (s := 2 / 3) (by norm_num) (by norm_num) (hFi.mono_set hsub)
      dsimp only at hs1 hs2
      have hp_a1 : p a b (1 / 3) = (1 - (1 / 3 : ℝ)) • a + (1 / 3 : ℝ) • b := rfl
      have hp_a2 : p a b (2 / 3) = (1 - (2 / 3 : ℝ)) • a + (2 / 3 : ℝ) • b := rfl
      have hp_eq1 : p b a (2 / 3) = (1 - (1 / 3 : ℝ)) • a + (1 / 3 : ℝ) • b := by
        ext <;> simp [p] <;> ring
      have hp_eq2 : p b a (1 / 3) = (1 - (2 / 3 : ℝ)) • a + (2 / 3 : ℝ) • b := by
        ext <;> simp [p] <;> ring
      constructor
      · rw [hp_a1, hp_eq1, triAvg_swap g b _]; linarith
      · rw [hp_a2, hp_eq2, triAvg_swap g b _]; linarith
    have d_uv : 0 < det2 g u₀ v₀ := by
      rw [show det2 g u₀ v₀ = (1 / 3 : ℝ) * det2 u₀ v₀ w₀ by dsimp only [g, det2]; simp; ring]; positivity
    have d_vw : 0 < det2 g v₀ w₀ := by
      rw [show det2 g v₀ w₀ = (1 / 3 : ℝ) * det2 u₀ v₀ w₀ by dsimp only [g, det2]; simp; ring]; positivity
    have d_wu : 0 < det2 g w₀ u₀ := by
      rw [show det2 g w₀ u₀ = (1 / 3 : ℝ) * det2 u₀ v₀ w₀ by dsimp only [g, det2]; simp; ring]; positivity
    have s_uv := hsec u₀ v₀ hu₀ hv₀ d_uv
    have s_vw := hsec v₀ w₀ hv₀ hw₀ d_vw
    have s_wu := hsec w₀ u₀ hw₀ hu₀ d_wu
    have hbary := tri_bary_split hFm hpos hFi
    change triAvg F u₀ v₀ w₀ = (triAvg F g u₀ v₀ + triAvg F g v₀ w₀ + triAvg F g w₀ u₀) / 3 at hbary
    linarith [s_uv.1, s_uv.2, s_vw.1, s_vw.2, s_wu.1, s_wu.2, hbary]
  -- Collapse F₁, F₂, F₃ sums across the 6 permutations
  have hc1 := hcollapse hm1 hi1
  have hc2 := hcollapse hm2 hi2
  have hbary3 := tri_bary_split hm3 hpos hi3
  change triAvg F₃ u₀ v₀ w₀ = (triAvg F₃ g u₀ v₀ + triAvg F₃ g v₀ w₀ + triAvg F₃ g w₀ u₀) / 3 at hbary3
  -- Normalize F₃ terms in p1..p6
  have e3_1 : triAvg F₃ v₀ w₀ u₀ = triAvg F₃ u₀ v₀ w₀ := by rw [triAvg_cyc_meas hm3, triAvg_cyc_meas hm3]
  have e3_2 : triAvg F₃ w₀ u₀ v₀ = triAvg F₃ u₀ v₀ w₀ := triAvg_cyc_meas hm3 _ _ _
  have e3_3 : triAvg F₃ u₀ w₀ v₀ = triAvg F₃ u₀ v₀ w₀ := triAvg_swap _ _ _
  have e3_4 : triAvg F₃ v₀ u₀ w₀ = triAvg F₃ u₀ v₀ w₀ := by rw [triAvg_swap, triAvg_cyc_meas hm3, triAvg_cyc_meas hm3]
  have e3_5 : triAvg F₃ w₀ v₀ u₀ = triAvg F₃ u₀ v₀ w₀ := by rw [triAvg_swap, triAvg_cyc_meas hm3]
  have e3_s1 : triAvg F₃ g w₀ v₀ = triAvg F₃ g v₀ w₀ := triAvg_swap _ _ _
  have e3_s2 : triAvg F₃ g u₀ w₀ = triAvg F₃ g w₀ u₀ := triAvg_swap _ _ _
  have e3_s3 : triAvg F₃ g v₀ u₀ = triAvg F₃ g u₀ v₀ := triAvg_swap _ _ _
  rw [e3_1] at p2; rw [e3_2] at p3; rw [e3_3, e3_s1] at p4; rw [e3_4, e3_s2] at p5; rw [e3_5, e3_s3] at p6
  linarith [p1, p2, p3, p4, p5, p6, hc1, hc2, hbary3]

/-- Barycentric inversion on a positively oriented triangle `P Q R`:
returns `(s₁, s₂)` such that `triMap P Q R (s₁, s₂) = x`. -/
def triCoord (P Q R x : Pt) : Pt :=
  (det2 R P x / det2 P Q R, det2 P Q x / det2 P Q R)

lemma triMap_triCoord {P Q R x : Pt} (hd : det2 P Q R ≠ 0) :
    triMap P Q R (triCoord P Q R x) = x := by
  ext <;> simp only [triMap, triCoord, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> field_simp [hd] <;> unfold det2 <;> ring

lemma triCoord_triMap {P Q R s : Pt} (hd : det2 P Q R ≠ 0) :
    triCoord P Q R (triMap P Q R s) = s := by
  ext <;> simp only [triCoord, triMap] <;> field_simp [hd] <;>
    simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma triCoord_mem_stdTri {P Q R x : Pt} (hpos : 0 < det2 P Q R) (hx : x ∈ tri P Q R) :
    triCoord P Q R x ∈ stdTri := by
  obtain ⟨s, hs, rfl⟩ := hx
  rwa [triCoord_triMap hpos.ne']

lemma continuous_triCoord (P Q R : Pt) : Continuous (triCoord P Q R) := by
  unfold triCoord det2; fun_prop

set_option maxHeartbeats 600000 in
/-- Helper splitting `tri B C D` into `tri B E D`, `tri E B C`, `tri E C D` for `quad_large_core`. -/
private lemma quad_BCD_E_split {l m : ℝ} (hl0 : 0 < l) (hl2 : l < 1 / 2)
    (hm0 : 0 < m) (hm2 : m ≤ 1 / 2) {h : Pt → ℝ} (hh : Continuous h) :
    let L := 1 - l; let M := 1 - m; let α := 1 - 2 * l
    let B : Pt := (0, -m); let C : Pt := (L, 0); let D : Pt := (0, M); let E : Pt := (α, 0)
    L * triAvg h B C D =
      α * triAvg h B E D + l * m * triAvg h E B C + l * M * triAvg h E C D := by
  intro L M α B C D E
  have hL0 : 0 < L := by dsimp only [L]; linarith
  have hM0 : 0 < M := by dsimp only [M]; linarith
  have hα0 : 0 < α := by dsimp only [α]; linarith
  let O : Pt := (0, 0)
  have dBCD : det2 B C D = L := by dsimp only [B, C, D, det2, L, M]; ring
  have dBED : det2 B E D = α := by dsimp only [B, E, D, det2, M]; ring
  have dEBC : det2 E B C = l * m := by dsimp only [E, B, C, det2, α, L]; ring
  have dECD : det2 E C D = l * M := by dsimp only [E, C, D, det2, α, L, M]; ring
  have dBCO : det2 B C O = L * m := by dsimp only [B, C, O, det2, L]; ring
  have dOCD : det2 O C D = L * M := by dsimp only [O, C, D, det2, L, M]; ring
  have dBEO : det2 B E O = α * m := by dsimp only [B, E, O, det2]; ring
  have dOED : det2 O E D = α * M := by dsimp only [O, E, D, det2, M]; ring
  have hO_BD : O ∈ tri B C D := by
    have : O = M • B + m • D := by ext <;> (simp [O, B, D, M]; try ring)
    rw [this]; exact tri_convex B C D (tri_vertex_mem B C D).1 (tri_vertex_mem B C D).2.2
      hM0.le hm0.le (by dsimp only [M]; ring)
  have hE_OC : E ∈ tri B C O := by
    have : E = (l / L) • O + (α / L) • C := by
      ext
      · simp [E, O, C]; field_simp [hL0.ne']
      · simp [E, O, C]
    rw [this]; exact tri_convex B C O (tri_vertex_mem B C O).2.2 (tri_vertex_mem B C O).2.1
      (div_nonneg hl0.le hL0.le) (div_nonneg hα0.le hL0.le)
      (by field_simp [hL0.ne']; dsimp only [α, L]; ring)
  have hE_OC' : E ∈ tri O C D := by
    have : E = (l / L) • O + (α / L) • C := by
      ext
      · simp [E, O, C]; field_simp [hL0.ne']
      · simp [E, O, C]
    rw [this]; exact tri_convex O C D (tri_vertex_mem O C D).1 (tri_vertex_mem O C D).2.1
      (div_nonneg hl0.le hL0.le) (div_nonneg hα0.le hL0.le)
      (by field_simp [hL0.ne']; dsimp only [α, L]; ring)
  have hO_BD' : O ∈ tri B E D := by
    have : O = M • B + m • D := by ext <;> (simp [O, B, D, M]; try ring)
    rw [this]; exact tri_convex B E D (tri_vertex_mem B E D).1 (tri_vertex_mem B E D).2.2
      hM0.le hm0.le (by dsimp only [M]; ring)
  have sp1 : L * triAvg h B C D = L * m * triAvg h B C O + L * M * triAvg h O C D := by
    have hsp := part2_cont hh (S := tri B C D) (u := O) (v := C)
      (by intro he; have := congrArg Prod.fst he; simp [O, C] at this; linarith)
      (by rw [dBCO]; positivity) (by rw [dOCD]; positivity)
      (by
        ext x; constructor
        · intro hx
          obtain ⟨hBC, hCD, hDB⟩ := (tri_mem_iff_det (by rw [dBCD]; positivity)).mp hx
          by_cases hy : x.2 ≤ 0
          · left; exact (tri_mem_iff_det (by rw [dBCO]; positivity)).mpr
              ⟨hBC, by simp [C, O, det2, L] at hy ⊢; nlinarith,
               by simp [O, B, D, det2, M] at hDB ⊢; nlinarith⟩
          · right; exact (tri_mem_iff_det (by rw [dOCD]; positivity)).mpr
              ⟨by simp [O, C, det2, L] at hy ⊢; nlinarith, hCD,
               by simp [D, O, B, det2, M] at hDB ⊢; nlinarith⟩
        · rintro (hx | hx)
          · exact tri_subset_quad (tri_convex B C D) (tri_vertex_mem B C D).1 (tri_vertex_mem B C D).2.1 hO_BD hx
          · exact tri_subset_quad (tri_convex B C D) hO_BD (tri_vertex_mem B C D).2.1 (tri_vertex_mem B C D).2.2 hx)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dBCO]; positivity)).mp hx1).2.1
        have a2 := ((tri_mem_iff_det (by rw [dOCD]; positivity)).mp hx2).1
        linarith [det2_swap C O x])
    rw [tri_int_meas hh.measurable (by rw [dBCD]; positivity), dBCD, dBCO, dOCD] at hsp; linarith
  have sp2 : L * m * triAvg h B C O = α * m * triAvg h B E O + l * m * triAvg h E B C := by
    have hsp := part2_cont hh (S := tri B C O) (u := B) (v := E)
      (by intro he; have := congrArg Prod.fst he; simp [B, E] at this; linarith)
      (by rw [dBEO]; positivity) (by rw [dEBC]; positivity)
      (by
        ext x; constructor
        · intro hx
          obtain ⟨hBC, hCO, hOB⟩ := (tri_mem_iff_det (by rw [dBCO]; positivity)).mp hx
          by_cases hBE : 0 ≤ det2 B E x
          · left; exact (tri_mem_iff_det (by rw [dBEO]; positivity)).mpr
              ⟨hBE, by simp [E, O, C, det2, L] at hCO ⊢; nlinarith, hOB⟩
          · right; exact (tri_mem_iff_det (by rw [dEBC]; positivity)).mpr
              ⟨by linarith [det2_swap E B x],
               hBC, by simp [C, E, O, det2, α, L] at hCO ⊢; nlinarith⟩
        · rintro (hx | hx)
          · exact tri_subset_quad (tri_convex B C O) (tri_vertex_mem B C O).1 hE_OC (tri_vertex_mem B C O).2.2 hx
          · exact tri_subset_quad (tri_convex B C O) hE_OC (tri_vertex_mem B C O).1 (tri_vertex_mem B C O).2.1 hx)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dBEO]; positivity)).mp hx1).1
        have a2 := ((tri_mem_iff_det (by rw [dEBC]; positivity)).mp hx2).1
        linarith [det2_swap E B x])
    rw [tri_int_meas hh.measurable (by rw [dBCO]; positivity), dBCO, dBEO, dEBC] at hsp; linarith
  have sp3 : L * M * triAvg h O C D = α * M * triAvg h O E D + l * M * triAvg h E C D := by
    have hsp := part2_cont hh (S := tri O C D) (u := E) (v := D)
      (by intro he; have := congrArg Prod.fst he; simp [E, D] at this; linarith)
      (by rw [dOED]; positivity) (by rw [dECD]; positivity)
      (by
        ext x; constructor
        · intro hx
          obtain ⟨hOC, hCD, hDO⟩ := (tri_mem_iff_det (by rw [dOCD]; positivity)).mp hx
          by_cases hED : 0 ≤ det2 E D x
          · left; exact (tri_mem_iff_det (by rw [dOED]; positivity)).mpr
              ⟨by simp [O, E, C, det2, L] at hOC ⊢; nlinarith, hED, hDO⟩
          · right; exact (tri_mem_iff_det (by rw [dECD]; positivity)).mpr
              ⟨by simp [E, C, O, det2, α, L] at hOC ⊢; nlinarith, hCD,
               by linarith [det2_swap D E x]⟩
        · rintro (hx | hx)
          · exact tri_subset_quad (tri_convex O C D) (tri_vertex_mem O C D).1 hE_OC' (tri_vertex_mem O C D).2.2 hx
          · exact tri_subset_quad (tri_convex O C D) hE_OC' (tri_vertex_mem O C D).2.1 (tri_vertex_mem O C D).2.2 hx)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dOED]; positivity)).mp hx1).2.1
        have a2 := ((tri_mem_iff_det (by rw [dECD]; positivity)).mp hx2).2.2
        linarith [det2_swap D E x])
    rw [tri_int_meas hh.measurable (by rw [dOCD]; positivity), dOCD, dOED, dECD] at hsp; linarith
  have sp4 : α * triAvg h B E D = α * m * triAvg h B E O + α * M * triAvg h O E D := by
    have hsp := part2_cont hh (S := tri B E D) (u := O) (v := E)
      (by intro he; have := congrArg Prod.fst he; simp [O, E] at this; linarith)
      (by rw [dBEO]; positivity) (by rw [dOED]; positivity)
      (by
        ext x; constructor
        · intro hx
          obtain ⟨hBE, hED, hDB⟩ := (tri_mem_iff_det (by rw [dBED]; positivity)).mp hx
          by_cases hy : x.2 ≤ 0
          · left; exact (tri_mem_iff_det (by rw [dBEO]; positivity)).mpr
              ⟨hBE, by simp [E, O, det2] at hy ⊢; nlinarith,
               by simp [O, B, D, det2, M] at hDB ⊢; nlinarith⟩
          · right; exact (tri_mem_iff_det (by rw [dOED]; positivity)).mpr
              ⟨by simp [O, E, det2] at hy ⊢; nlinarith, hED,
               by simp [D, O, B, det2, M] at hDB ⊢; nlinarith⟩
        · rintro (hx | hx)
          · exact tri_subset_quad (tri_convex B E D) (tri_vertex_mem B E D).1 (tri_vertex_mem B E D).2.1 hO_BD' hx
          · exact tri_subset_quad (tri_convex B E D) hO_BD' (tri_vertex_mem B E D).2.1 (tri_vertex_mem B E D).2.2 hx)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dBEO]; positivity)).mp hx1).2.1
        have a2 := ((tri_mem_iff_det (by rw [dOED]; positivity)).mp hx2).1
        linarith [det2_swap E O x])
    rw [tri_int_meas hh.measurable (by rw [dBED]; positivity), dBED, dBEO, dOED] at hsp; linarith
  linarith

set_option maxHeartbeats 600000 in
/-- Shared `lem:chord` + `prop:large` core: for `0 < l ≤ m ≤ 1/2` (`α = 1 - 2l > 0`),
produces `t = [BED]` and `rR = 2ρ` satisfying `k = α t + ((1 - α)/2) rR` and the
two additive bounds from `lem:add` + `lem:chord`. -/
private lemma quad_large_core {l m : ℝ} (hl0 : 0 < l) (hl2 : l < 1 / 2)
    (hm0 : 0 < m) (hm2 : m ≤ 1 / 2) {n : ℕ} {h : Pt → ℝ} (hh : Continuous h)
    (hH : ∀ x : Fin n → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (n : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i))
    (hn : n = 4 ∨ n = 5) :
    let α := 1 - 2 * l
    ∃ t rR : ℝ,
      2 * ∫ x in Q l m, h x = α * t + ((1 - α) / 2) * rR ∧
      0 ≤ t ∧
      (n = 4 → 0 ≤ 2 * t + rR) ∧
      (n = 5 → 0 ≤ 2 * rR + t) := by
  intro α
  let L := 1 - l; let M := 1 - m; let β := 1 - 2 * m
  have hL0 : 0 < L := by dsimp only [L]; linarith
  have hM0 : 0 < M := by dsimp only [M]; linarith
  have hα0 : 0 < α := by dsimp only [α]; linarith
  let A : Pt := (-l, 0); let B : Pt := (0, -m); let C : Pt := (L, 0); let D : Pt := (0, M)
  let E : Pt := (α, 0); let F : Pt := (0, β)
  let g : Pt := ((1 - 2 * l) / 3, (1 - 2 * m) / 3)
  have hK := Q_convex l m
  have hA : A ∈ Q l m := by dsimp only [Q, A, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hB : B ∈ Q l m := by dsimp only [Q, B, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC : C ∈ Q l m := by dsimp only [Q, C, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hD : D ∈ Q l m := by dsimp only [Q, D, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hE : E ∈ Q l m := by
    have : E = l • A + L • C := by ext <;> (simp [E, A, C, α, L]; try ring)
    rw [this]; exact hK hA hC hl0.le hL0.le (by dsimp only [L]; ring)
  have hF : F ∈ Q l m := by
    have : F = m • B + M • D := by ext <;> (simp [F, B, D, β, M]; try ring)
    rw [this]; exact hK hB hD hm0.le hM0.le (by dsimp only [M]; ring)
  have dBED : det2 B E D = α := by dsimp only [B, E, D, det2, M]; ring
  have dFED : det2 F E D = α * m := by dsimp only [F, E, D, det2, β, M]; ring
  have dFBE : det2 F B E = α * M := by dsimp only [F, B, E, det2, β, M]; ring
  have dABD : det2 A B D = l := by dsimp only [A, B, D, det2, M]; ring
  have dBCD : det2 B C D = L := by dsimp only [B, C, D, det2, L, M]; ring
  have dEBC : det2 E B C = l * m := by dsimp only [E, B, C, det2, α, L]; ring
  have dECD : det2 E C D = l * M := by dsimp only [E, C, D, det2, α, L, M]; ring
  have dBCE : det2 B C E = l * m := by dsimp only [B, C, E, det2, α, L]; ring
  -- Self-chord map on `T = tri B E D`: `xT(W) + yT(W) + W = 3g`.
  let xT : Pt → Pt := fun W => triMap E D B (triCoord B E D W)
  let yT : Pt → Pt := fun W => triMap D B E (triCoord B E D W)
  let ψT : Pt → ℝ := fun W => h (xT W) + h (yT W)
  have hψT_cont : Continuous ψT :=
    (hh.comp ((continuous_triMap E D B).comp (continuous_triCoord B E D))).add
      (hh.comp ((continuous_triMap D B E).comp (continuous_triCoord B E D)))
  have hT_mem (W : Pt) (hW : W ∈ tri B E D) : xT W ∈ Q l m ∧ yT W ∈ Q l m := by
    have hs := triCoord_mem_stdTri (by rw [dBED]; positivity) hW
    exact ⟨tri_subset_quad hK hE hD hB ⟨_, hs, rfl⟩,
           tri_subset_quad hK hD hB hE ⟨_, hs, rfl⟩⟩
  have hT_sum (W : Pt) : xT W + yT W + W = (3 : ℝ) • g := by
    have hW := triMap_triCoord (P := B) (Q := E) (R := D) (x := W) (by rw [dBED]; positivity)
    set s := triCoord B E D W
    have h1 := congrArg Prod.fst hW; have h2 := congrArg Prod.snd hW
    ext <;> simp only [xT, yT, triMap, B, E, D, g, α, M, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢ <;> linarith
  have hψT_avg : triAvg ψT B E D = 2 * triAvg h B E D := by
    have hi (P Q R : Pt) : IntegrableOn (fun s => h (triMap P Q R s)) stdTri :=
      (hh.comp (continuous_triMap P Q R)).continuousOn.integrableOn_compact stdTri_compact
    have hcongr : (fun s => ψT (triMap B E D s)) =
        (fun s => h (triMap E D B s) + h (triMap D B E s)) := by
      funext s; simp only [ψT, xT, yT, triCoord_triMap (by rw [dBED]; positivity)]
    have h1 : triAvg h E D B = triAvg h B E D := by rw [triAvg_cyc hh, triAvg_cyc hh]
    have h2 : triAvg h D B E = triAvg h B E D := triAvg_cyc hh D B E
    change 2 * ∫ s in stdTri, ψT (triMap B E D s) = 2 * triAvg h B E D
    rw [hcongr, integral_add (hi E D B) (hi D B E), mul_add]
    change triAvg h E D B + triAvg h D B E = 2 * triAvg h B E D
    rw [h1, h2]; ring
  -- Exterior-chord map on `T = tri B E D = tri F E D ∪ tri F B E`: `xR(W) + yR(W) + W = 3g`.
  let xR1 : Pt → Pt := fun W => triMap A D B (triCoord F E D W)
  let yR1 : Pt → Pt := fun W => triMap C B E (triCoord F E D W)
  let xR2 : Pt → Pt := fun W => triMap A D B (triCoord F B E W)
  let yR2 : Pt → Pt := fun W => triMap C E D (triCoord F B E W)
  let xR : Pt → Pt := fun W => if 0 ≤ det2 F E W then xR1 W else xR2 W
  let yR : Pt → Pt := fun W => if 0 ≤ det2 F E W then yR1 W else yR2 W
  let ψR : Pt → ℝ := fun W => h (xR W) + h (yR W)
  have hS_meas : MeasurableSet {W : Pt | 0 ≤ det2 F E W} :=
    isClosed_le continuous_const (continuous_det2_right F E) |>.measurableSet
  have hψR_eq : ψR = Set.piecewise {W : Pt | 0 ≤ det2 F E W}
      (fun W => h (xR1 W) + h (yR1 W)) (fun W => h (xR2 W) + h (yR2 W)) := by
    funext W; by_cases hW : 0 ≤ det2 F E W <;> simp [ψR, xR, yR, Set.piecewise, hW]
  have hψR1_cont : Continuous (fun W => h (xR1 W) + h (yR1 W)) :=
    (hh.comp ((continuous_triMap A D B).comp (continuous_triCoord F E D))).add
      (hh.comp ((continuous_triMap C B E).comp (continuous_triCoord F E D)))
  have hψR2_cont : Continuous (fun W => h (xR2 W) + h (yR2 W)) :=
    (hh.comp ((continuous_triMap A D B).comp (continuous_triCoord F B E))).add
      (hh.comp ((continuous_triMap C E D).comp (continuous_triCoord F B E)))
  have hψR_meas : Measurable ψR := by
    rw [hψR_eq]; exact hψR1_cont.measurable.piecewise hS_meas hψR2_cont.measurable
  have hψR_int : IntegrableOn ψR (tri B E D) := by
    rw [hψR_eq]
    exact Integrable.piecewise hS_meas
      (hψR1_cont.continuousOn.integrableOn_compact (tri_compact B E D)).integrableOn
      (hψR2_cont.continuousOn.integrableOn_compact (tri_compact B E D)).integrableOn
  have hT_split : tri B E D = tri F E D ∪ tri F B E := by
    have hF_mem : F ∈ tri B E D := by
      have : F = m • B + M • D := by ext <;> (simp [F, B, D, β, M]; try ring)
      rw [this]; exact tri_convex B E D (tri_vertex_mem B E D).1 (tri_vertex_mem B E D).2.2
        hm0.le hM0.le (by dsimp only [M]; ring)
    ext x; constructor
    · intro hx
      obtain ⟨hBE, hED, hDB⟩ := (tri_mem_iff_det (by rw [dBED]; positivity)).mp hx
      by_cases hFE : 0 ≤ det2 F E x
      · left; exact (tri_mem_iff_det (by rw [dFED]; positivity)).mpr
          ⟨hFE, hED, by simp [D, F, B, det2, β, M] at hDB ⊢; nlinarith⟩
      · right; exact (tri_mem_iff_det (by rw [dFBE]; positivity)).mpr
          ⟨by simp [F, B, D, det2, β, M] at hDB ⊢; nlinarith, hBE,
           by have : det2 E F x = -det2 F E x := by unfold det2; ring
              linarith⟩
    · rintro (hx | hx)
      · exact tri_subset_quad (tri_convex B E D) hF_mem (tri_vertex_mem B E D).2.1 (tri_vertex_mem B E D).2.2 hx
      · exact tri_subset_quad (tri_convex B E D) hF_mem (tri_vertex_mem B E D).1 (tri_vertex_mem B E D).2.1 hx
  have hR_mem (W : Pt) (hW : W ∈ tri B E D) : xR W ∈ Q l m ∧ yR W ∈ Q l m := by
    by_cases hFE : 0 ≤ det2 F E W
    · simp only [xR, yR, hFE, ↓reduceIte]
      have hW1 : W ∈ tri F E D := by
        obtain ⟨hBE, hED, hDB⟩ := (tri_mem_iff_det (by rw [dBED]; positivity)).mp hW
        exact (tri_mem_iff_det (by rw [dFED]; positivity)).mpr
          ⟨hFE, hED, by simp [D, F, B, det2, β, M] at hDB ⊢; nlinarith⟩
      have hs := triCoord_mem_stdTri (by rw [dFED]; positivity) hW1
      exact ⟨tri_subset_quad hK hA hD hB ⟨_, hs, rfl⟩,
             tri_subset_quad hK hC hB hE ⟨_, hs, rfl⟩⟩
    · simp only [xR, yR, hFE, ↓reduceIte]
      have hW2 : W ∈ tri F B E := by
        obtain ⟨hBE, hED, hDB⟩ := (tri_mem_iff_det (by rw [dBED]; positivity)).mp hW
        exact (tri_mem_iff_det (by rw [dFBE]; positivity)).mpr
          ⟨by simp [F, B, D, det2, β, M] at hDB ⊢; nlinarith, hBE,
           by have : det2 E F W = -det2 F E W := by unfold det2; ring
              linarith⟩
      have hs := triCoord_mem_stdTri (by rw [dFBE]; positivity) hW2
      exact ⟨tri_subset_quad hK hA hD hB ⟨_, hs, rfl⟩,
             tri_subset_quad hK hC hE hD ⟨_, hs, rfl⟩⟩
  have hR_sum (W : Pt) : xR W + yR W + W = (3 : ℝ) • g := by
    by_cases hFE : 0 ≤ det2 F E W
    · simp only [xR, yR, hFE, ↓reduceIte]
      have hW := triMap_triCoord (P := F) (Q := E) (R := D) (x := W) (by rw [dFED]; positivity)
      set s := triCoord F E D W
      have h1 := congrArg Prod.fst hW; have h2 := congrArg Prod.snd hW
      ext <;> simp only [xR1, yR1, triMap, A, B, C, D, E, F, g, α, β, L, M, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢ <;> linarith
    · simp only [xR, yR, hFE, ↓reduceIte]
      have hW := triMap_triCoord (P := F) (Q := B) (R := E) (x := W) (by rw [dFBE]; positivity)
      set s := triCoord F B E W
      have h1 := congrArg Prod.fst hW; have h2 := congrArg Prod.snd hW
      ext <;> simp only [xR2, yR2, triMap, A, B, C, D, E, F, g, α, β, L, M, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢ <;> linarith
  -- Compute `triAvg ψR B E D = [ADB] + m [CBE] + M [CED]`.
  have hψR_avg : triAvg ψR B E D =
      triAvg h A B D + m * triAvg h E B C + M * triAvg h E C D := by
    have hsp := part2_meas hψR_meas (S := tri B E D) (u := F) (v := E)
      (by intro he; have := congrArg Prod.fst he; simp [F, E] at this; linarith)
      (by rw [dFED]; positivity) (by rw [dFBE]; positivity) hT_split
      (hψR_int.mono_set (by rw [hT_split]; exact subset_union_left))
      (hψR_int.mono_set (by rw [hT_split]; exact subset_union_right))
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dFED]; positivity)).mp hx1).1
        have a2 := ((tri_mem_iff_det (by rw [dFBE]; positivity)).mp hx2).2.2
        have hneg : det2 E F x = -det2 F E x := by unfold det2; ring
        linarith)
    rw [tri_int_meas hψR_meas (by rw [dBED]; positivity), dBED, dFED, dFBE] at hsp
    have h1_avg : triAvg ψR F E D = triAvg h A B D + triAvg h E B C := by
      have hi (P Q R : Pt) : IntegrableOn (fun s => h (triMap P Q R s)) stdTri :=
        (hh.comp (continuous_triMap P Q R)).continuousOn.integrableOn_compact stdTri_compact
      have hcongr : ∀ s ∈ stdTri, ψR (triMap F E D s) = h (triMap A D B s) + h (triMap C B E s) := by
        intro s hs
        have hFE : 0 ≤ det2 F E (triMap F E D s) := by
          have : det2 F E (triMap F E D s) = s.2 * det2 F E D := by
            simp [triMap, det2]; ring
          rw [this, dFED]; exact mul_nonneg hs.2.1 (by positivity)
        simp only [ψR, xR, yR, hFE, ↓reduceIte, xR1, yR1, triCoord_triMap (by rw [dFED]; positivity)]
      have heq := setIntegral_congr_fun (μ := (volume : Measure Pt)) stdTri_compact.measurableSet hcongr
      change 2 * ∫ s in stdTri, ψR (triMap F E D s) = triAvg h A B D + triAvg h E B C
      rw [heq, integral_add (hi A D B) (hi C B E), mul_add]
      change triAvg h A D B + triAvg h C B E = triAvg h A B D + triAvg h E B C
      rw [triAvg_swap A D B, triAvg_swap C B E, triAvg_cyc hh C E B]
    have h2_avg : triAvg ψR F B E = triAvg h A B D + triAvg h E C D := by
      have hi (P Q R : Pt) : IntegrableOn (fun s => h (triMap P Q R s)) stdTri :=
        (hh.comp (continuous_triMap P Q R)).continuousOn.integrableOn_compact stdTri_compact
      have hae : ∀ᵐ s ∂(volume : Measure Pt).restrict stdTri,
          ψR (triMap F B E s) = h (triMap A D B s) + h (triMap C E D s) := by
        have hnull : (volume : Measure Pt) {s : Pt | s.1 = 0} = 0 := by
          have := line_null (a := (1 : ℝ)) (b := 0) (c := 0) (Or.inl one_ne_zero)
          simpa using this
        have h1 : ∀ᵐ s ∂(volume : Measure Pt).restrict stdTri, s ∈ stdTri :=
          ae_restrict_mem stdTri_compact.measurableSet
        have h2 : ∀ᵐ s ∂(volume : Measure Pt).restrict stdTri, s.1 ≠ 0 :=
          ae_restrict_of_ae (by rw [ae_iff]; simpa using hnull)
        filter_upwards [h1, h2] with s hs hne
        have hs1 : 0 < s.1 := lt_of_le_of_ne hs.1 hne.symm
        have hFE : ¬ (0 ≤ det2 F E (triMap F B E s)) := by
          have : det2 F E (triMap F B E s) = -s.1 * det2 F B E := by
            simp [triMap, det2]; ring
          rw [this, dFBE]
          have hpos' : 0 < s.1 * (α * M) := mul_pos hs1 (mul_pos hα0 hM0)
          linarith
        simp only [ψR, xR, yR, hFE, ↓reduceIte, xR2, yR2, triCoord_triMap (by rw [dFBE]; positivity)]
      have heq : ∫ s in stdTri, ψR (triMap F B E s) =
          ∫ s in stdTri, (h (triMap A D B s) + h (triMap C E D s)) := integral_congr_ae hae
      change 2 * ∫ s in stdTri, ψR (triMap F B E s) = triAvg h A B D + triAvg h E C D
      rw [heq, integral_add (hi A D B) (hi C E D), mul_add]
      change triAvg h A D B + triAvg h C E D = triAvg h A B D + triAvg h E C D
      rw [triAvg_swap A D B, triAvg_cyc hh C E D, triAvg_swap E D C]
    rw [h1_avg, h2_avg] at hsp
    have hMsum : m + M = 1 := by dsimp only [M]; ring
    nlinarith only [hsp, hα0, hMsum]
  -- Decompose `2 ∫_{Q l m} h = α [BED] + l ([ABD] + m [EBC] + M [ECD])`.
  have hk_eq : 2 * ∫ x in Q l m, h x =
      α * triAvg h B E D + ((1 - α) / 2) * triAvg ψR B E D := by
    have hQ_lr : 2 * ∫ x in Q l m, h x = l * triAvg h A B D + L * triAvg h B C D := by
      have hsp := part2_cont hh (S := Q l m) (u := B) (v := D)
        (by intro he; have := congrArg Prod.snd he; simp [B, D] at this; linarith)
        (by rw [dABD]; positivity) (by rw [dBCD]; positivity)
        (by
          ext x; constructor
          · intro ⟨e1, e2, e3, e4⟩
            by_cases hx0 : x.1 ≤ 0
            · left; exact (tri_mem_iff_det (by rw [dABD]; positivity)).mpr
                ⟨e1, by simp [B, D, det2, M] at hx0 ⊢; nlinarith, e4⟩
            · right; exact (tri_mem_iff_det (by rw [dBCD]; positivity)).mpr
                ⟨e2, e3, by simp [D, B, det2, M] at hx0 ⊢; nlinarith⟩
          · rintro (hx | hx)
            · exact tri_subset_quad hK hA hB hD hx
            · exact tri_subset_quad hK hB hC hD hx)
        (fun x hx1 hx2 => by
          have a1 := ((tri_mem_iff_det (by rw [dABD]; positivity)).mp hx1).2.1
          have a2 := ((tri_mem_iff_det (by rw [dBCD]; positivity)).mp hx2).2.2
          have hneg : det2 D B x = -det2 B D x := by unfold det2; ring
          linarith)
      rw [dABD, dBCD] at hsp; linarith
    have hBCD_sp : L * triAvg h B C D =
        α * triAvg h B E D + l * m * triAvg h E B C + l * M * triAvg h E C D :=
      quad_BCD_E_split hl0 hl2 hm0 hm2 hh
    rw [hQ_lr, hBCD_sp, hψR_avg]
    have hl_eq : l = (1 - α) / 2 := by dsimp only [α]; ring
    rw [hl_eq]; ring
  -- Apply `tri_additive_avg` to `T = tri B E D`!
  have hg_BED : (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • E + (1 / 3 : ℝ) • D = g := by
    ext <;> simp [B, E, D, g, α, M] <;> ring
  have hh_int : IntegrableOn h (tri B E D) := hh.continuousOn.integrableOn_compact (tri_compact B E D)
  have hψT_int : IntegrableOn ψT (tri B E D) := hψT_cont.continuousOn.integrableOn_compact (tri_compact B E D)
  refine ⟨triAvg h B E D, triAvg ψR B E D, hk_eq, ?_, ?_, ?_⟩
  · -- `0 ≤ t` for both `n = 4` and `n = 5`
    rcases hn with rfl | rfl
    · have h4 := tri_additive_avg (by rw [dBED]; positivity) hh.measurable hh.measurable hψT_cont.measurable
        hh_int hh_int hψT_int (fun x hx y hy z hz hsum => by
          rw [hg_BED] at hsum
          let v : Fin 4 → Pt := ![x, y, xT z, yT z]
          have hv : ∀ i, v i ∈ Q l m := by
            intro i; fin_cases i
            · exact tri_subset_quad hK hB hE hD hx
            · exact tri_subset_quad hK hB hE hD hy
            · exact (hT_mem z hz).1
            · exact (hT_mem z hz).2
          have hvs : ∑ i, v i = (4 : ℝ) • g := by
            have h0 : v 0 = x := rfl; have h1 : v 1 = y := rfl
            have h2 : v 2 = xT z := rfl; have h3 : v 3 = yT z := rfl
            rw [Fin.sum_univ_four, h0, h1, h2, h3]
            have hs1 := hT_sum z
            have hx1 := congrArg Prod.fst hsum; have hx2 := congrArg Prod.snd hsum
            have ht1 := congrArg Prod.fst hs1; have ht2 := congrArg Prod.snd hs1
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2 ht1 ht2
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
          have hr := hH v hv hvs
          have h0 : v 0 = x := rfl; have h1 : v 1 = y := rfl
          have h2 : v 2 = xT z := rfl; have h3 : v 3 = yT z := rfl
          rw [Fin.sum_univ_four, h0, h1, h2, h3] at hr
          dsimp only [ψT]; linarith)
      rw [hψT_avg] at h4; linarith
    · have h5 := tri_additive_avg (by rw [dBED]; positivity) hψT_cont.measurable hψT_cont.measurable hh.measurable
        hψT_int hψT_int hh_int (fun x hx y hy z hz hsum => by
          rw [hg_BED] at hsum
          let v : Fin 5 → Pt := ![xT x, yT x, xT y, yT y, z]
          have hv : ∀ i, v i ∈ Q l m := by
            intro i; fin_cases i
            · exact (hT_mem x hx).1
            · exact (hT_mem x hx).2
            · exact (hT_mem y hy).1
            · exact (hT_mem y hy).2
            · exact tri_subset_quad hK hB hE hD hz
          have hvs : ∑ i, v i = (5 : ℝ) • g := by
            have h0 : v 0 = xT x := rfl; have h1 : v 1 = yT x := rfl
            have h2 : v 2 = xT y := rfl; have h3 : v 3 = yT y := rfl; have h4 : v 4 = z := rfl
            rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
            have hs1 := hT_sum x; have hs2 := hT_sum y
            have hx1 := congrArg Prod.fst hsum; have hx2 := congrArg Prod.snd hsum
            have ht1 := congrArg Prod.fst hs1; have ht2 := congrArg Prod.snd hs1
            have hu1 := congrArg Prod.fst hs2; have hu2 := congrArg Prod.snd hs2
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2 ht1 ht2 hu1 hu2
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
          have hr := hH v hv hvs
          have h0 : v 0 = xT x := rfl; have h1 : v 1 = yT x := rfl
          have h2 : v 2 = xT y := rfl; have h3 : v 3 = yT y := rfl; have h4 : v 4 = z := rfl
          rw [Fin.sum_univ_five, h0, h1, h2, h3, h4] at hr
          dsimp only [ψT]; linarith)
      rw [hψT_avg] at h5; linarith
  · intro hn4; subst hn4
    have h4 := tri_additive_avg (by rw [dBED]; positivity) hh.measurable hh.measurable hψR_meas
      hh_int hh_int hψR_int (fun x hx y hy z hz hsum => by
        rw [hg_BED] at hsum
        let v : Fin 4 → Pt := ![x, y, xR z, yR z]
        have hv : ∀ i, v i ∈ Q l m := by
          intro i; fin_cases i
          · exact tri_subset_quad hK hB hE hD hx
          · exact tri_subset_quad hK hB hE hD hy
          · exact (hR_mem z hz).1
          · exact (hR_mem z hz).2
        have hvs : ∑ i, v i = (4 : ℝ) • g := by
          have h0 : v 0 = x := rfl; have h1 : v 1 = y := rfl
          have h2 : v 2 = xR z := rfl; have h3 : v 3 = yR z := rfl
          rw [Fin.sum_univ_four, h0, h1, h2, h3]
          have hs1 := hR_sum z
          have hx1 := congrArg Prod.fst hsum; have hx2 := congrArg Prod.snd hsum
          have ht1 := congrArg Prod.fst hs1; have ht2 := congrArg Prod.snd hs1
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2 ht1 ht2
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
        have hr := hH v hv hvs
        have h0 : v 0 = x := rfl; have h1 : v 1 = y := rfl
        have h2 : v 2 = xR z := rfl; have h3 : v 3 = yR z := rfl
        rw [Fin.sum_univ_four, h0, h1, h2, h3] at hr
        dsimp only [ψR]; linarith)
    linarith
  · intro hn5; subst hn5
    have h5 := tri_additive_avg (by rw [dBED]; positivity) hψR_meas hψR_meas hh.measurable
      hψR_int hψR_int hh_int (fun x hx y hy z hz hsum => by
        rw [hg_BED] at hsum
        let v : Fin 5 → Pt := ![xR x, yR x, xR y, yR y, z]
        have hv : ∀ i, v i ∈ Q l m := by
          intro i; fin_cases i
          · exact (hR_mem x hx).1
          · exact (hR_mem x hx).2
          · exact (hR_mem y hy).1
          · exact (hR_mem y hy).2
          · exact tri_subset_quad hK hB hE hD hz
        have hvs : ∑ i, v i = (5 : ℝ) • g := by
          have h0 : v 0 = xR x := rfl; have h1 : v 1 = yR x := rfl
          have h2 : v 2 = xR y := rfl; have h3 : v 3 = yR y := rfl; have h4 : v 4 = z := rfl
          rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
          have hs1 := hR_sum x; have hs2 := hR_sum y
          have hx1 := congrArg Prod.fst hsum; have hx2 := congrArg Prod.snd hsum
          have ht1 := congrArg Prod.fst hs1; have ht2 := congrArg Prod.snd hs1
          have hu1 := congrArg Prod.fst hs2; have hu2 := congrArg Prod.snd hs2
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2 ht1 ht2 hu1 hu2
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
        have hr := hH v hv hvs
        have h0 : v 0 = xR x := rfl; have h1 : v 1 = yR x := rfl
        have h2 : v 2 = xR y := rfl; have h3 : v 3 = yR y := rfl; have h4 : v 4 = z := rfl
        rw [Fin.sum_univ_five, h0, h1, h2, h3, h4] at hr
        dsimp only [ψR]; linarith)
    linarith

lemma quad_dual_large_four {l m : ℝ} (hl0 : 0 < l) (hl4 : l ≤ 1 / 4)
    (hm0 : 0 < m) (hm2 : m ≤ 1 / 2) {h : Pt → ℝ} (hh : Continuous h)
    (hH : ∀ x : Fin 4 → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (4 : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) :
    0 ≤ ∫ x in Q l m, h x := by
  obtain ⟨t, rR, hk, ht, h4, _⟩ := quad_large_core hl0 (by linarith) hm0 hm2 hh hH (Or.inl rfl)
  have h4' := h4 rfl
  nlinarith only [hk, ht, h4', hl0, hl4]

lemma quad_dual_large_five {l m : ℝ} (hl0 : 0 < l) (hl5 : l ≤ 2 / 5)
    (hm0 : 0 < m) (hm2 : m ≤ 1 / 2) {h : Pt → ℝ} (hh : Continuous h)
    (hH : ∀ x : Fin 5 → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (5 : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) :
    0 ≤ ∫ x in Q l m, h x := by
  obtain ⟨t, rR, hk, ht, _, h5⟩ := quad_large_core hl0 (by linarith) hm0 hm2 hh hH (Or.inr rfl)
  have h5' := h5 rfl
  nlinarith only [hk, ht, h5', hl0, hl5]

/-! ## Section 3: Order 4 for Small Reflected Triangle (`prop:four`, `0 ≤ β ≤ α ≤ 1/2`) -/

/-- Partition of `Q l m` into 4 triangles meeting at an interior point `P` (`det2 > 0` on all 4 sides). -/
lemma quad_star_part {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1)
    {S : Pt} {h : Pt → ℝ} (hh : Continuous h)
    (hAB : 0 < det2 (-l, 0) (0, -m) S) (hBC : 0 < det2 (0, -m) (1 - l, 0) S)
    (hCD : 0 < det2 (1 - l, 0) (0, 1 - m) S) (hDA : 0 < det2 (0, 1 - m) (-l, 0) S) :
    2 * ∫ x in Q l m, h x =
      det2 (-l, 0) (0, -m) S * triAvg h (-l, 0) (0, -m) S +
      det2 (0, -m) (1 - l, 0) S * triAvg h (0, -m) (1 - l, 0) S +
      det2 (1 - l, 0) (0, 1 - m) S * triAvg h (1 - l, 0) (0, 1 - m) S +
      det2 (0, 1 - m) (-l, 0) S * triAvg h (0, 1 - m) (-l, 0) S := by
  let A : Pt := (-l, 0); let B : Pt := (0, -m); let C : Pt := (1 - l, 0); let D : Pt := (0, 1 - m)
  have hK := Q_convex l m
  have hA : A ∈ Q l m := by dsimp only [Q, A, det2, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hB : B ∈ Q l m := by dsimp only [Q, B, det2, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC : C ∈ Q l m := by dsimp only [Q, C, det2, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hD : D ∈ Q l m := by dsimp only [Q, D, det2, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hS : S ∈ Q l m := ⟨hAB.le, hBC.le, hCD.le, hDA.le⟩
  have hSA_ne : S ≠ A := by intro he; rw [he, det2_self_ends] at hAB; exact lt_irrefl 0 hAB
  have hSB_ne : S ≠ B := by intro he; rw [he, det2_self_right] at hAB; exact lt_irrefl 0 hAB
  have hSC_ne : S ≠ C := by intro he; rw [he, det2_self_right] at hBC; exact lt_irrefl 0 hBC
  have hSD_ne : S ≠ D := by intro he; rw [he, det2_self_right] at hCD; exact lt_irrefl 0 hCD
  -- Partition `Q l m = (tri A B S ∪ tri B C S) ∪ (tri C D S ∪ tri D A S)`
  -- Use ray signs `det2 S A x`, `det2 S B x`, `det2 S C x`, `det2 S D x`!
  -- Note: for `x ∈ tri A B S`, `0 ≤ det2 B S x` (= `det2 S B x ≤ 0`) and `0 ≤ det2 S A x`.
  have hQ_eq : Q l m = (tri A B S ∪ tri B C S) ∪ (tri C D S ∪ tri D A S) := by
    ext x; constructor
    · intro ⟨e1, e2, e3, e4⟩
      -- Every `x ∈ Q l m` has a unique radial sector around `S`; check the 4 half-plane signs!
      have hsum_det : det2 A B x * det2 C D S + det2 B C x * det2 D A S ≥ 0 := by positivity
      by_cases hSA : 0 ≤ det2 S A x
      · by_cases hSB : 0 ≤ det2 S B x
        · by_cases hSC : 0 ≤ det2 S C x
          · by_cases hSD : 0 ≤ det2 S D x
            · -- All four `det2 S V x ≥ 0` forces `x = S`, since `S` is strictly inside `Q`!
              have hS_x : x = S := by
                have h1 : det2 S A x * det2 S B C ≥ 0 := by
                  have : det2 S B C = det2 B C S := by unfold det2; ring
                  rw [this]; exact mul_nonneg hSA hBC.le
                -- Express `x - S` as nonnegative combo? Better: `det2 S A x, det2 S B x, det2 S C x, det2 S D x ≥ 0`
                -- Since `det2 A B S > 0`, `B - S` and `A - S` span, and `C - S = -c1(A-S) - c2(B-S)` with `c1,c2`?
                -- Even simpler: compute `det2 B C S * det2 S A x + ...`? Let's check exact linear identity!
                -- For ANY 4 points `A,B,C,D,S,x`:
                -- `det2 B D S * (x - S)`... actually `det2 A C S` is a single line!
                -- Direct: `A = (-l, 0), C = (1-l, 0)` gives `L * det2 S A x + l * det2 S C x = ...`
                have hid1 : det2 S A x + det2 S C x = (1 - 2 * l - 2 * S.1) * (x.2 - S.2) + 2 * S.2 * (x.1 - S.1) := by
                  dsimp only [A, C, det2]; ring
                -- Actually `det2 A B S * det2 S C x + det2 B C S * det2 S A x = det2 A C S * det2 S B x` (Plücker!)
                -- Even better: `S ∈ interior Q`, so `0 ∈ interior (conv {A-S, B-S, C-S, D-S})`!
                -- Explicitly:
                have hc1 : det2 C D S * det2 S A x + det2 D A S * det2 S C x +
                    det2 A B S * det2 S C x + det2 B C S * det2 S A x =
                    (det2 C D S + det2 B C S) * det2 S A x + (det2 D A S + det2 A B S) * det2 S C x := by ring
                -- Wait: `(1 - l - S.1) * det2 S A x + (l + S.1) * det2 S C x` eliminates `(x.2 - S.2)`!
                -- Better: write `u = x.1 - S.1, v = x.2 - S.2`:
                -- `hSA : (-l - S.1)*v + S.2*u ≥ 0`
                -- `hSB : (-S.1)*v + (m + S.2)*u ≥ 0`
                -- `hSC : (1 - l - S.1)*v + S.2*u ≥ 0`
                -- `hSD : (-S.1)*v + (S.2 - (1 - m))*u ≥ 0`
                -- Check `S.1 ∈ (-l, 1-l)` and `S.2 ∈ (-m, 1-m)` from `hAB, hBC, hCD, hDA`!
                have hS1_gt : -l < S.1 := by unfold det2 at hAB hDA; nlinarith
                have hS1_lt : S.1 < 1 - l := by unfold det2 at hBC hCD; nlinarith
                have hS2_gt : -m < S.2 := by unfold det2 at hAB hBC; nlinarith
                have hS2_lt : S.2 < 1 - m := by unfold det2 at hCD hDA; nlinarith
                -- Notice `det2 S B x` and `det2 S D x` have opposite signs on `u`, and `det2 S A x`, `det2 S C x` on `v`!
                -- Combine `hSA, hSC` with `(1-l-S.1)` and `(l+S.1)` -> `S.2 * (x.1 - S.1) ≥ 0`!
                -- Combine `hSB, hSD` with `(1-m-S.2)` and `(m+S.2)` -> `-S.1 * (x.2 - S.2) ≥ 0`!
                -- Even simpler: by `hAB, hBC, hCD, hDA`, `det2 A B S * (x - S)`?
                -- Wait: `hAB`: `l * S.2 + m * (S.1 + l) > 0`, etc.
                -- Take `p1 = det2 B C S > 0, p2 = det2 C D S > 0, p3 = det2 D A S > 0, p4 = det2 A B S > 0`:
                -- Actually `det2 S A x` = `(-l - S.1) * (x.2 - S.2) - (-S.2) * (x.1 - S.1)`!
                -- Let's check: the weighted sum `wA*(A-S) + wB*(B-S) + wC*(C-S) + wD*(D-S) = 0` with `wA,wB,wC,wD > 0`!
                -- Namely: `wA = (1 - l - S.1) > 0, wC = (l + S.1) > 0` gives `wA*(A-S) + wC*(C-S) = (0, -S.2)`!
                -- And `wB = (1 - m - S.2) > 0, wD = (m + S.2) > 0` gives `wB*(B-S) + wD*(D-S) = (-S.1, 0)`!
                -- No, `wA + wC = 1`, `wA*(A.1 - S.1) + wC*(C.1 - S.1) = (1-l-S.1)(-l-S.1) + (l+S.1)(1-l-S.1) = 0`!
                -- Wait: that gives `wA * det2 S A x + wC * det2 S C x = S.2 * (x.1 - S.1)`!
                -- Better: `hSA, hSB, hSC, hSD` ALREADY force `x = S` via `det2 B C S * det2 S A x + det2 C D S * det2 S B x + det2 D A S * det2 S C x + det2 A B S * det2 S D x = 0`?!
                -- CHECK THAT IDENTITY!
                -- Sum of `det2 P_{i+1} P_{i+2} S * (P_i - S)`? For a cyclic quad, let `v_i = P_i - S`.
                -- Since `det2 v_i v_{i+1} > 0`, the sum `(det2 v_1 v_2) v_0 + ...`:
                -- Wait: `det2 (v_1) (v_2) * v_0 + det2 (v_2) (v_0) * v_1 + det2 (v_0) (v_1) * v_2 = 0` (Cramer's rule in 2D)!
                -- Apply Cramer to `(vA, vB, vC)` and `(vA, vC, vD)`!
                -- `det2 vB vC * det2 S A x + det2 vC vA * det2 S B x + det2 vA vB * det2 S C x = 0`!
                -- `det2 vC vD * det2 S A x + det2 vD vA * det2 S C x + det2 vA vC * det2 S D x = 0`!
                -- ADD THEM!! Since `det2 vC vA + det2 vA vC = 0`, Wait: `det2 vC vA = -det2 vA vC`!
                -- If `det2 A C S ≥ 0` (i.e. `S.2 ≥ 0`), then `det2 vA vC = det2 A C S ≥ 0`, so in the FIRST eq `det2 vC vA ≤ 0` -> wait!
                -- Even simpler: if `S.2 ≥ 0`: `det2 vA vC ≥ 0` -> in the SECOND eq, ALL THREE coefficients `det2 C D S > 0, det2 D A S > 0, det2 A C S ≥ 0` are NONNEGATIVE!!
                -- So `det2 C D S * det2 S A x + det2 D A S * det2 S C x + det2 A C S * det2 S D x = 0`, forcing `det2 S A x = 0` AND `det2 S C x = 0`!
                -- And since `det2 A C S ≥ 0`... wait, if `S.2 = 0`, `A, S, C` are collinear, then `det2 B D S` uses `S.1`!
                -- In ALL cases, `det2 A B S * det2 S D x + ...` — NO! Just note if `hSA, hSB, hSC, hSD` all hold, then `x ∈ tri A B S` ONLY needs `det2 B S x ≥ 0` which is `-det2 S B x ≥ 0` i.e. `det2 S B x = 0`!
                -- WAIT A SECOND!! We DON'T EVEN NEED `x = S`! We ONLY need `¬(0 < det2 S A x ∧ 0 < det2 S B x ∧ 0 < det2 S C x ∧ 0 < det2 S D x)`?
                -- Even simpler: check `0 ≤ det2 S A x ∧ 0 ≤ det2 S B x ∧ 0 ≤ det2 S C x ∧ 0 ≤ det2 S D x` implies `det2 S A x = 0 ∧ det2 S B x = 0 ∧ det2 S C x = 0 ∧ det2 S D x = 0`!
                have hcr1 : det2 B C S * det2 S A x + det2 A B S * det2 S C x = det2 A C S * det2 S B x := by
                  dsimp only [A, B, C, det2]; ring
                have hcr2 : det2 C D S * det2 S A x + det2 D A S * det2 S C x = -det2 A C S * det2 S D x := by
                  dsimp only [A, C, D, det2]; ring
                have hcr3 : det2 C D S * det2 S B x + det2 B C S * det2 S D x = det2 B D S * det2 S C x := by
                  dsimp only [B, C, D, det2]; ring
                have hcr4 : det2 D A S * det2 S B x + det2 A B S * det2 S D x = -det2 B D S * det2 S A x := by
                  dsimp only [A, B, D, det2]; ring
                have hzA : det2 S A x = 0 := by
                  rcases le_total 0 (det2 A C S) with hac | hac
                  · nlinarith only [hcr2, hCD, hDA, hSA, hSC, hSD, hac]
                  · nlinarith only [hcr1, hBC, hAB, hSA, hSC, hSB, hac]
                have hzB : det2 S B x = 0 := by
                  rcases le_total 0 (det2 B D S) with hbd | hbd
                  · nlinarith only [hcr4, hDA, hAB, hSB, hSD, hSA, hbd]
                  · nlinarith only [hcr3, hCD, hBC, hSB, hSD, hSC, hbd]
                have hdetAB : det2 A B S ≠ 0 := hAB.ne'
                have hdet_eq : det2 A B S * (x.1 - S.1) = (B.1 - S.1) * det2 S A x - (A.1 - S.1) * det2 S B x ∧
                    det2 A B S * (x.2 - S.2) = (B.2 - S.2) * det2 S A x - (A.2 - S.2) * det2 S B x := by
                  constructor <;> (dsimp only [det2]; ring)
                rw [hzA, hzB] at hdet_eq
                ext
                · nlinarith only [hdet_eq.1, hAB]
                · nlinarith only [hdet_eq.2, hAB]
              rw [hS_x]
              left; left; exact (tri_vertex_mem A B S).2.2
            · -- `hSA, hSB, hSC ≥ 0` and `hSD < 0`: `x ∈ tri C D S`!
              right; left; exact (tri_mem_iff_det hCD).mpr
                ⟨e3, by linarith [det2_swap D S x], hSC⟩
          · -- `hSA, hSB ≥ 0` and `hSC < 0`: `x ∈ tri B C S`!
            left; right; exact (tri_mem_iff_det hBC).mpr
              ⟨e2, by linarith [det2_swap C S x], hSB⟩
        · -- `hSA ≥ 0` and `hSB < 0`: `x ∈ tri A B S`!
          left; left; exact (tri_mem_iff_det hAB).mpr
            ⟨e1, by linarith [det2_swap B S x], hSA⟩
      · -- `hSA < 0`: check `hSD`!
        by_cases hSD : 0 ≤ det2 S D x
        · -- `hSD ≥ 0` and `hSA < 0`: `x ∈ tri D A S`!
          right; right; exact (tri_mem_iff_det hDA).mpr
            ⟨e4, by linarith [det2_swap A S x], hSD⟩
        · by_cases hSC : 0 ≤ det2 S C x
          · -- `hSC ≥ 0` and `hSD < 0`: `x ∈ tri C D S`!
            right; left; exact (tri_mem_iff_det hCD).mpr
              ⟨e3, by linarith [det2_swap D S x], hSC⟩
          · by_cases hSB : 0 ≤ det2 S B x
            · -- `hSB ≥ 0` and `hSC < 0`: `x ∈ tri B C S`!
              left; right; exact (tri_mem_iff_det hBC).mpr
                ⟨e2, by linarith [det2_swap C S x], hSB⟩
            · -- All four `< 0` is impossible by the exact same Cramer identity!
              exfalso
              have hcr1 : det2 B C S * det2 S A x + det2 A B S * det2 S C x = det2 A C S * det2 S B x := by
                dsimp only [A, B, C, det2]; ring
              have hcr2 : det2 C D S * det2 S A x + det2 D A S * det2 S C x = -det2 A C S * det2 S D x := by
                dsimp only [A, C, D, det2]; ring
              rcases le_total 0 (det2 A C S) with hac | hac
              · nlinarith only [hcr2, hCD, hDA, hSA, hSC, hSD, hac]
              · nlinarith only [hcr1, hBC, hAB, hSA, hSC, hSB, hac]
    · rintro ((hx | hx) | (hx | hx))
      · exact tri_subset_quad hK hA hB hS hx
      · exact tri_subset_quad hK hB hC hS hx
      · exact tri_subset_quad hK hC hD hS hx
      · exact tri_subset_quad hK hD hA hS hx
  -- Pairwise a.e. disjointness of the 4 star sectors around `S`!
  have hdisj_pair {P₁ Q₁ P₂ Q₂ : Pt} (h1 : 0 < det2 P₁ Q₁ S) (h2 : 0 < det2 P₂ Q₂ S)
      (hsep : ∀ x ∈ tri P₁ Q₁ S, x ∈ tri P₂ Q₂ S → det2 S P₁ x = 0 ∨ det2 S Q₁ x = 0) :
      AEDisjoint volume (tri P₁ Q₁ S) (tri P₂ Q₂ S) := by
    have hP1_ne : S ≠ P₁ := by intro he; rw [he, det2_self_ends] at h1; exact lt_irrefl 0 h1
    have hQ1_ne : S ≠ Q₁ := by intro he; rw [he, det2_self_right] at h1; exact lt_irrefl 0 h1
    have hnull : volume ({x : Pt | det2 S P₁ x = 0} ∪ {x : Pt | det2 S Q₁ x = 0}) = 0 :=
      measure_union_null (det_line_null hP1_ne) (det_line_null hQ1_ne)
    exact measure_mono_null (fun x ⟨hx1, hx2⟩ => hsep x hx1 hx2) hnull
  have hAB_BC : AEDisjoint volume (tri A B S) (tri B C S) :=
    hdisj_pair hAB hBC (fun x hx1 hx2 => Or.inr (by
      have a1 := ((tri_mem_iff_det hAB).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hBC).mp hx2).2.2
      linarith [det2_swap B S x]))
  have hCD_DA : AEDisjoint volume (tri C D S) (tri D A S) :=
    hdisj_pair hCD hDA (fun x hx1 hx2 => Or.inr (by
      have a1 := ((tri_mem_iff_det hCD).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hDA).mp hx2).2.2
      linarith [det2_swap D S x]))
  have hAB_CD : AEDisjoint volume (tri A B S) (tri C D S) :=
    hdisj_pair hAB hCD (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det hAB).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hAB).mp hx1).2.2
      have c1 := ((tri_mem_iff_det hCD).mp hx2).2.1
      have c2 := ((tri_mem_iff_det hCD).mp hx2).2.2
      -- `x ∈ tri A B S ∩ tri C D S` lies on `x = S`!
      have hcr1 : det2 B C S * det2 S A x + det2 A B S * det2 S C x = det2 A C S * det2 S B x := by
        dsimp only [A, B, C, det2]; ring
      have hcr2 : det2 C D S * det2 S A x + det2 D A S * det2 S C x = -det2 A C S * det2 S D x := by
        dsimp only [A, C, D, det2]; ring
      have hB' : det2 S B x ≤ 0 := by linarith [det2_swap B S x]
      have hD' : det2 S D x ≤ 0 := by linarith [det2_swap D S x]
      left
      rcases le_total 0 (det2 A C S) with hac | hac
      · nlinarith only [hcr1, hBC, hAB, a2, c2, hB', hac]
      · nlinarith only [hcr2, hCD, hDA, a2, c2, hD', hac])
  have hAB_DA : AEDisjoint volume (tri A B S) (tri D A S) :=
    hdisj_pair hAB hDA (fun x hx1 hx2 => Or.inl (by
      have a1 := ((tri_mem_iff_det hAB).mp hx1).2.2
      have a2 := ((tri_mem_iff_det hDA).mp hx2).2.1
      linarith [det2_swap A S x]))
  have hBC_CD : AEDisjoint volume (tri B C S) (tri C D S) :=
    hdisj_pair hBC hCD (fun x hx1 hx2 => Or.inr (by
      have a1 := ((tri_mem_iff_det hBC).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hCD).mp hx2).2.2
      linarith [det2_swap C S x]))
  have hBC_DA : AEDisjoint volume (tri B C S) (tri D A S) :=
    hdisj_pair hBC hDA (fun x hx1 hx2 => by
      have b1 := ((tri_mem_iff_det hBC).mp hx1).2.1
      have b2 := ((tri_mem_iff_det hBC).mp hx1).2.2
      have d1 := ((tri_mem_iff_det hDA).mp hx2).2.1
      have d2 := ((tri_mem_iff_det hDA).mp hx2).2.2
      have hcr3 : det2 C D S * det2 S B x + det2 B C S * det2 S D x = det2 B D S * det2 S C x := by
        dsimp only [B, C, D, det2]; ring
      have hcr4 : det2 D A S * det2 S B x + det2 A B S * det2 S D x = -det2 B D S * det2 S A x := by
        dsimp only [A, B, D, det2]; ring
      have hC' : det2 S C x ≤ 0 := by linarith [det2_swap C S x]
      have hA' : det2 S A x ≤ 0 := by linarith [det2_swap A S x]
      left
      rcases le_total 0 (det2 B D S) with hbd | hbd
      · nlinarith only [hcr3, hCD, hBC, b2, d2, hC', hbd]
      · nlinarith only [hcr4, hDA, hAB, b2, d2, hA', hbd])
  have hdisj_all : AEDisjoint volume (tri A B S ∪ tri B C S) (tri C D S ∪ tri D A S) := by
    have h1 : AEDisjoint volume (tri A B S) (tri C D S ∪ tri D A S) := hAB_CD.union_right hAB_DA
    have h2 : AEDisjoint volume (tri B C S) (tri C D S ∪ tri D A S) := hBC_CD.union_right hBC_DA
    exact h1.union_left h2
  have hi (P Q R : Pt) : IntegrableOn h (tri P Q R) :=
    hh.continuousOn.integrableOn_compact (tri_compact P Q R)
  have htot : ∫ x in Q l m, h x =
      (∫ x in tri A B S, h x) + (∫ x in tri B C S, h x) +
      ((∫ x in tri C D S, h x) + ∫ x in tri D A S, h x) := by
    rw [hQ_eq, setIntegral_union₀ hdisj_all ((tri_measurable C D S).union (tri_measurable D A S)).nullMeasurableSet
      ((hi A B S).union (hi B C S)) ((hi C D S).union (hi D A S)),
      setIntegral_union₀ hAB_BC (tri_measurable B C S).nullMeasurableSet (hi A B S) (hi B C S),
      setIntegral_union₀ hCD_DA (tri_measurable D A S).nullMeasurableSet (hi C D S) (hi D A S)]
  rw [tri_int_meas hh.measurable hAB, tri_int_meas hh.measurable hBC,
      tri_int_meas hh.measurable hCD, tri_int_meas hh.measurable hDA] at htot
  linarith

/-- Second partition of `BCDP` around its interior point `Q₀` for `prop:four`. -/
private lemma quad4_BCDP_fan {l m : ℝ} (_hl0 : 0 < l) (hlm : l ≤ m) (hm2 : m ≤ 1 / 2)
    (hl_lt : l < 1 / 2) (hl4 : 1 / 4 ≤ l) {h : Pt → ℝ} (hh : Continuous h) :
    let L := 1 - l; let M := 1 - m; let α := 1 - 2 * l; let β := 1 - 2 * m
    let B : Pt := (0, -m); let C : Pt := (L, 0); let D : Pt := (0, M)
    let P : Pt := ((5 * α - 3) / 6, β / 3); let Q₀ : Pt := (α / 6, 2 * β / 3)
    det2 B C P * triAvg h B C P + det2 C D P * triAvg h C D P =
      det2 B C Q₀ * triAvg h B C Q₀ + det2 C D Q₀ * triAvg h C D Q₀ +
      det2 D P Q₀ * triAvg h D P Q₀ + det2 P B Q₀ * triAvg h P B Q₀ := by
  intro L M α β B C D P Q₀
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα2 : α ≤ 1 / 2 := by dsimp only [α]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
  have hβα : β ≤ α := by dsimp only [α, β]; linarith
  have dBCP : det2 B C P = (3 - α - 2 * β + 2 * α * β) / 6 := by dsimp only [B, C, P, det2, α, β, L]; ring
  have dCDP : det2 C D P = (3 - α + 2 * β - 2 * α * β) / 6 := by dsimp only [C, D, P, det2, α, β, L, M]; ring
  have dBCQ : det2 B C Q₀ = (3 + 2 * α + β + 2 * α * β) / 12 := by dsimp only [B, C, Q₀, det2, α, β, L]; ring
  have dCDQ : det2 C D Q₀ = (3 + 2 * α - β - 2 * α * β) / 12 := by dsimp only [C, D, Q₀, det2, α, β, L, M]; ring
  have dDPQ : det2 D P Q₀ = (3 - 4 * α - β + 2 * α * β) / 12 := by dsimp only [D, P, Q₀, det2, α, β, M]; ring
  have dPBQ : det2 P B Q₀ = (3 - 4 * α + β - 2 * α * β) / 12 := by dsimp only [P, B, Q₀, det2, α, β]; ring
  have hBCP : 0 < det2 B C P := by rw [dBCP]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hCDP : 0 < det2 C D P := by rw [dCDP]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hBCQ : 0 < det2 B C Q₀ := by rw [dBCQ]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hCDQ : 0 < det2 C D Q₀ := by rw [dCDQ]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hDPQ : 0 < det2 D P Q₀ := by rw [dDPQ]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hPBQ : 0 < det2 P B Q₀ := by rw [dPBQ]; nlinarith only [hα0, hα2, hβ0, hβα]
  -- Define the convex quadrilateral `BCDP` by its 4 edge half-planes.
  let R : Set Pt := {x | 0 ≤ det2 B C x ∧ 0 ≤ det2 C D x ∧ 0 ≤ det2 D P x ∧ 0 ≤ det2 P B x}
  have hR_conv : Convex ℝ R := by
    rintro x hx y hy a b ha hb hab
    have hcomb (U V : Pt) (c1 : 0 ≤ det2 U V x) (c2 : 0 ≤ det2 U V y) :
        0 ≤ det2 U V (a • x + b • y) := by
      have hb' : b = 1 - a := by linarith
      have heq : det2 U V (a • x + b • y) = a * det2 U V x + b * det2 U V y := by
        subst hb'; unfold det2; simp; ring
      rw [heq]; exact add_nonneg (mul_nonneg ha c1) (mul_nonneg hb c2)
    exact ⟨hcomb B C hx.1 hy.1, hcomb C D hx.2.1 hy.2.1, hcomb D P hx.2.2.1 hy.2.2.1, hcomb P B hx.2.2.2 hy.2.2.2⟩
  have hB_R : B ∈ R := by
    dsimp only [R, mem_ofPred_eq]
    have d1 : det2 C D B = L := by dsimp only [B, C, D, det2, L, M]; ring
    have d2 : det2 D P B = (3 - 5 * α) / 6 := by dsimp only [D, P, B, det2, α, M]; ring
    exact ⟨by rw [det2_self_ends], by rw [d1]; linarith, by rw [d2]; linarith, by rw [det2_self_right]⟩
  have hC_R : C ∈ R := by
    dsimp only [R, mem_ofPred_eq]
    have d1 : det2 D P C = det2 C D P := by unfold det2; ring
    have d2 : det2 P B C = det2 B C P := by unfold det2; ring
    exact ⟨by rw [det2_self_right], by rw [det2_self_ends], by rw [d1]; exact hCDP.le, by rw [d2]; exact hBCP.le⟩
  have hD_R : D ∈ R := by
    dsimp only [R, mem_ofPred_eq]
    have d1 : det2 B C D = L := by dsimp only [B, C, D, det2, L, M]; ring
    have d2 : det2 P B D = (3 - 5 * α) / 6 := by dsimp only [P, B, D, det2, α, M]; ring
    exact ⟨by rw [d1]; linarith, by rw [det2_self_right], by rw [det2_self_ends], by rw [d2]; linarith⟩
  have hP_R : P ∈ R := ⟨hBCP.le, hCDP.le, by rw [det2_self_right], by rw [det2_self_ends]⟩
  have hQ_R : Q₀ ∈ R := ⟨hBCQ.le, hCDQ.le, hDPQ.le, hPBQ.le⟩
  -- First partition: `R = tri B C P ∪ tri C D P`.
  have hR_1 : ∫ x in R, h x = (det2 B C P / 2) * triAvg h B C P + (det2 C D P / 2) * triAvg h C D P := by
    apply part2_cont hh (u := C) (v := P)
      (by intro he; have := congrArg Prod.fst he; simp [C, P, L, α] at this; linarith) hBCP hCDP
    · ext x; constructor
      · intro ⟨e1, e2, e3, e4⟩
        by_cases hCP : 0 ≤ det2 C P x
        · left; exact (tri_mem_iff_det hBCP).mpr ⟨e1, hCP, e4⟩
        · right; exact (tri_mem_iff_det hCDP).mpr
            ⟨e2, e3, by linarith [det2_swap P C x]⟩
      · rintro (hx | hx)
        · exact tri_subset_quad hR_conv hB_R hC_R hP_R hx
        · exact tri_subset_quad hR_conv hC_R hD_R hP_R hx
    · intro x hx1 hx2
      have a1 := ((tri_mem_iff_det hBCP).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hCDP).mp hx2).2.2
      linarith [det2_swap P C x]
  -- Second partition: `R = (tri B C Q₀ ∪ tri C D Q₀) ∪ (tri D P Q₀ ∪ tri P B Q₀)`.
  have hR_eq2 : R = (tri B C Q₀ ∪ tri C D Q₀) ∪ (tri D P Q₀ ∪ tri P B Q₀) := by
    ext x
    have hcr1 : det2 C D Q₀ * det2 Q₀ B x + det2 B C Q₀ * det2 Q₀ D x = det2 B D Q₀ * det2 Q₀ C x := by
      dsimp only [B, C, D, det2]; ring
    have hcr2 : det2 D P Q₀ * det2 Q₀ B x + det2 P B Q₀ * det2 Q₀ D x = -det2 B D Q₀ * det2 Q₀ P x := by
      dsimp only [B, D, P, det2]; ring
    have hcr3 : det2 D P Q₀ * det2 Q₀ C x + det2 C D Q₀ * det2 Q₀ P x = det2 C P Q₀ * det2 Q₀ D x := by
      dsimp only [C, D, P, det2]; ring
    have hcr4 : det2 P B Q₀ * det2 Q₀ C x + det2 B C Q₀ * det2 Q₀ P x = -det2 C P Q₀ * det2 Q₀ B x := by
      dsimp only [B, C, P, det2]; ring
    constructor
    · intro ⟨e1, e2, e3, e4⟩
      by_cases hQB : 0 ≤ det2 Q₀ B x
      · by_cases hQC : 0 ≤ det2 Q₀ C x
        · by_cases hQD : 0 ≤ det2 Q₀ D x
          · by_cases hQP : 0 ≤ det2 Q₀ P x
            · have hzB : det2 Q₀ B x = 0 := by
                rcases le_total 0 (det2 B D Q₀) with hbd | hbd
                · nlinarith only [hcr2, hDPQ, hPBQ, hQB, hQD, hQP, hbd]
                · nlinarith only [hcr1, hCDQ, hBCQ, hQB, hQD, hQC, hbd]
              have hzC : det2 Q₀ C x = 0 := by
                rcases le_total 0 (det2 C P Q₀) with hcp | hcp
                · nlinarith only [hcr4, hPBQ, hBCQ, hQC, hQP, hQB, hcp]
                · nlinarith only [hcr3, hDPQ, hCDQ, hQC, hQP, hQD, hcp]
              have hdet_eq : det2 B C Q₀ * (x.1 - Q₀.1) = (C.1 - Q₀.1) * det2 Q₀ B x - (B.1 - Q₀.1) * det2 Q₀ C x ∧
                  det2 B C Q₀ * (x.2 - Q₀.2) = (C.2 - Q₀.2) * det2 Q₀ B x - (B.2 - Q₀.2) * det2 Q₀ C x := by
                constructor <;> (dsimp only [det2]; ring)
              rw [hzB, hzC] at hdet_eq
              have hxQ : x = Q₀ := by ext <;> [nlinarith only [hdet_eq.1, hBCQ]; nlinarith only [hdet_eq.2, hBCQ]]
              rw [hxQ]; left; left; exact (tri_vertex_mem B C Q₀).2.2
            · right; left; exact (tri_mem_iff_det hDPQ).mpr
                ⟨e3, by linarith [det2_swap P Q₀ x], hQD⟩
          · left; right; exact (tri_mem_iff_det hCDQ).mpr
              ⟨e2, by linarith [det2_swap D Q₀ x], hQC⟩
        · left; left; exact (tri_mem_iff_det hBCQ).mpr
            ⟨e1, by linarith [det2_swap C Q₀ x], hQB⟩
      · by_cases hQP : 0 ≤ det2 Q₀ P x
        · right; right; exact (tri_mem_iff_det hPBQ).mpr
            ⟨e4, by linarith [det2_swap B Q₀ x], hQP⟩
        · by_cases hQD : 0 ≤ det2 Q₀ D x
          · right; left; exact (tri_mem_iff_det hDPQ).mpr
              ⟨e3, by linarith [det2_swap P Q₀ x], hQD⟩
          · by_cases hQC : 0 ≤ det2 Q₀ C x
            · left; right; exact (tri_mem_iff_det hCDQ).mpr
                ⟨e2, by linarith [det2_swap D Q₀ x], hQC⟩
            · exfalso
              rcases le_total 0 (det2 B D Q₀) with hbd | hbd
              · nlinarith only [hcr2, hDPQ, hPBQ, hQB, hQD, hQP, hbd]
              · nlinarith only [hcr1, hCDQ, hBCQ, hQB, hQD, hQC, hbd]
    · rintro ((hx | hx) | (hx | hx))
      · exact tri_subset_quad hR_conv hB_R hC_R hQ_R hx
      · exact tri_subset_quad hR_conv hC_R hD_R hQ_R hx
      · exact tri_subset_quad hR_conv hD_R hP_R hQ_R hx
      · exact tri_subset_quad hR_conv hP_R hB_R hQ_R hx
  have hdisj_pair {U₁ V₁ U₂ V₂ : Pt} (h1 : 0 < det2 U₁ V₁ Q₀) (h2 : 0 < det2 U₂ V₂ Q₀)
      (hsep : ∀ x ∈ tri U₁ V₁ Q₀, x ∈ tri U₂ V₂ Q₀ → det2 Q₀ U₁ x = 0 ∨ det2 Q₀ V₁ x = 0) :
      AEDisjoint volume (tri U₁ V₁ Q₀) (tri U₂ V₂ Q₀) := by
    have hU : Q₀ ≠ U₁ := by intro he; rw [he, det2_self_ends] at h1; exact lt_irrefl 0 h1
    have hV : Q₀ ≠ V₁ := by intro he; rw [he, det2_self_right] at h1; exact lt_irrefl 0 h1
    exact measure_mono_null (fun x ⟨hx1, hx2⟩ => hsep x hx1 hx2)
      (measure_union_null (det_line_null hU) (det_line_null hV))
  have dBC_CD : AEDisjoint volume (tri B C Q₀) (tri C D Q₀) :=
    hdisj_pair hBCQ hCDQ (fun x hx1 hx2 => Or.inr (by
      have a1 := ((tri_mem_iff_det hBCQ).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hCDQ).mp hx2).2.2
      linarith [det2_swap C Q₀ x]))
  have dDP_PB : AEDisjoint volume (tri D P Q₀) (tri P B Q₀) :=
    hdisj_pair hDPQ hPBQ (fun x hx1 hx2 => Or.inr (by
      have a1 := ((tri_mem_iff_det hDPQ).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hPBQ).mp hx2).2.2
      linarith [det2_swap P Q₀ x]))
  have dBC_DP : AEDisjoint volume (tri B C Q₀) (tri D P Q₀) :=
    hdisj_pair hBCQ hDPQ (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det hBCQ).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hBCQ).mp hx1).2.2
      have b1 := ((tri_mem_iff_det hDPQ).mp hx2).2.1
      have b2 := ((tri_mem_iff_det hDPQ).mp hx2).2.2
      have hcr1 : det2 C D Q₀ * det2 Q₀ B x + det2 B C Q₀ * det2 Q₀ D x = det2 B D Q₀ * det2 Q₀ C x := by
        dsimp only [B, C, D, det2]; ring
      have hcr2 : det2 D P Q₀ * det2 Q₀ B x + det2 P B Q₀ * det2 Q₀ D x = -det2 B D Q₀ * det2 Q₀ P x := by
        dsimp only [B, D, P, det2]; ring
      have hC' : det2 Q₀ C x ≤ 0 := by linarith [det2_swap C Q₀ x]
      have hP' : det2 Q₀ P x ≤ 0 := by linarith [det2_swap P Q₀ x]
      left
      rcases le_total 0 (det2 B D Q₀) with hbd | hbd
      · nlinarith only [hcr1, hCDQ, hBCQ, a2, b2, hC', hbd]
      · nlinarith only [hcr2, hDPQ, hPBQ, a2, b2, hP', hbd])
  have dBC_PB : AEDisjoint volume (tri B C Q₀) (tri P B Q₀) :=
    hdisj_pair hBCQ hPBQ (fun x hx1 hx2 => Or.inl (by
      have a1 := ((tri_mem_iff_det hBCQ).mp hx1).2.2
      have a2 := ((tri_mem_iff_det hPBQ).mp hx2).2.1
      linarith [det2_swap B Q₀ x]))
  have dCD_DP : AEDisjoint volume (tri C D Q₀) (tri D P Q₀) :=
    hdisj_pair hCDQ hDPQ (fun x hx1 hx2 => Or.inr (by
      have a1 := ((tri_mem_iff_det hCDQ).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hDPQ).mp hx2).2.2
      linarith [det2_swap D Q₀ x]))
  have dCD_PB : AEDisjoint volume (tri C D Q₀) (tri P B Q₀) :=
    hdisj_pair hCDQ hPBQ (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det hCDQ).mp hx1).2.1
      have a2 := ((tri_mem_iff_det hCDQ).mp hx1).2.2
      have b1 := ((tri_mem_iff_det hPBQ).mp hx2).2.1
      have b2 := ((tri_mem_iff_det hPBQ).mp hx2).2.2
      have hcr3 : det2 D P Q₀ * det2 Q₀ C x + det2 C D Q₀ * det2 Q₀ P x = det2 C P Q₀ * det2 Q₀ D x := by
        dsimp only [C, D, P, det2]; ring
      have hcr4 : det2 P B Q₀ * det2 Q₀ C x + det2 B C Q₀ * det2 Q₀ P x = -det2 C P Q₀ * det2 Q₀ B x := by
        dsimp only [B, C, P, det2]; ring
      have hD' : det2 Q₀ D x ≤ 0 := by linarith [det2_swap D Q₀ x]
      have hB' : det2 Q₀ B x ≤ 0 := by linarith [det2_swap B Q₀ x]
      left
      rcases le_total 0 (det2 C P Q₀) with hcp | hcp
      · nlinarith only [hcr3, hDPQ, hCDQ, a2, b2, hD', hcp]
      · nlinarith only [hcr4, hPBQ, hBCQ, a2, b2, hB', hcp])
  have hi (U V W : Pt) : IntegrableOn h (tri U V W) :=
    hh.continuousOn.integrableOn_compact (tri_compact U V W)
  have hR_2 : ∫ x in R, h x =
      (det2 B C Q₀ / 2) * triAvg h B C Q₀ + (det2 C D Q₀ / 2) * triAvg h C D Q₀ +
      ((det2 D P Q₀ / 2) * triAvg h D P Q₀ + (det2 P B Q₀ / 2) * triAvg h P B Q₀) := by
    rw [hR_eq2, setIntegral_union₀ ((dBC_DP.union_right dBC_PB).union_left (dCD_DP.union_right dCD_PB))
      ((tri_measurable D P Q₀).union (tri_measurable P B Q₀)).nullMeasurableSet
      ((hi B C Q₀).union (hi C D Q₀)) ((hi D P Q₀).union (hi P B Q₀)),
      setIntegral_union₀ dBC_CD (tri_measurable C D Q₀).nullMeasurableSet (hi B C Q₀) (hi C D Q₀),
      setIntegral_union₀ dDP_PB (tri_measurable P B Q₀).nullMeasurableSet (hi D P Q₀) (hi P B Q₀),
      tri_int_meas hh.measurable hBCQ, tri_int_meas hh.measurable hCDQ,
      tri_int_meas hh.measurable hDPQ, tri_int_meas hh.measurable hPBQ]
  linarith

set_option maxHeartbeats 600000 in
/-- Grunspan's Proposition 4 (`prop:four`): for `0 ≤ β ≤ α ≤ 1/2` (`1/4 ≤ l ≤ m ≤ 1/2`),
every continuous `h` nonnegative on centered 4-tuples has `0 ≤ ∫_{Q l m} h`. -/
lemma quad_dual_small_four {l m : ℝ} (hl4 : 1 / 4 ≤ l) (hlm : l ≤ m) (hm2 : m ≤ 1 / 2)
    {h : Pt → ℝ} (hh : Continuous h)
    (hH : ∀ x : Fin 4 → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (4 : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) :
    0 ≤ ∫ x in Q l m, h x := by
  by_cases hl_half : l = 1 / 2
  · -- Parallelogram `l = m = 1/2`, centrally symmetric about `g = (0, 0)`.
    have hm_half : m = 1 / 2 := by linarith
    subst hl_half; subst hm_half
    have hpt (x : Pt) (hx : x ∈ Q (1 / 2) (1 / 2)) : 0 ≤ h x + h (-x) := by
      have hneg : -x ∈ Q (1 / 2) (1 / 2) := by
        rcases x with ⟨x1, x2⟩
        obtain ⟨e1, e2, e3, e4⟩ := hx
        simp only [Q, det2, mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at e1 e2 e3 e4 ⊢
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      let v : Fin 4 → Pt := ![x, -x, x, -x]
      have hv : ∀ i, v i ∈ Q (1 / 2) (1 / 2) := by intro i; fin_cases i <;> assumption
      have hs : ∑ i, v i = (4 : ℝ) • ((1 - 2 * (1 / 2 : ℝ)) / 3, (1 - 2 * (1 / 2 : ℝ)) / 3) := by
        have h0 : v 0 = x := rfl; have h1 : v 1 = -x := rfl
        have h2 : v 2 = x := rfl; have h3 : v 3 = -x := rfl
        rw [Fin.sum_univ_four, h0, h1, h2, h3]; ext <;> simp
      have hr := hH v hv hs
      have h0 : v 0 = x := rfl; have h1 : v 1 = -x := rfl
      have h2 : v 2 = x := rfl; have h3 : v 3 = -x := rfl
      rw [Fin.sum_univ_four, h0, h1, h2, h3] at hr; linarith
    have hneg_Q : (Neg.neg : Pt → Pt) ⁻¹' Q (1 / 2) (1 / 2) = Q (1 / 2) (1 / 2) := by
      ext ⟨x, y⟩; simp only [Q, mem_preimage, mem_ofPred_eq, det2, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hmp : MeasurePreserving (Neg.neg : Pt → Pt) (volume : Measure Pt) volume :=
      (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
    have hint_neg : ∫ x in Q (1 / 2) (1 / 2), h (-x) = ∫ x in Q (1 / 2) (1 / 2), h x := by
      have heq := hmp.setIntegral_preimage_emb (Homeomorph.neg Pt).measurableEmbedding h (Q (1 / 2) (1 / 2))
      rwa [hneg_Q] at heq
    have hKc := Q_compact (l := 1 / 2) (m := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnn := setIntegral_nonneg (μ := (volume : Measure Pt)) hKc.measurableSet hpt
    have hneg_int : IntegrableOn (fun x : Pt => h (-x)) (Q (1 / 2) (1 / 2)) :=
      (hh.comp continuous_neg).continuousOn.integrableOn_compact hKc
    rw [integral_add (hh.continuousOn.integrableOn_compact hKc) hneg_int, hint_neg] at hnn
    linarith
  have hl_lt : l < 1 / 2 := lt_of_le_of_ne (by linarith) hl_half
  have hl0 : 0 < l := by linarith
  have hm0 : 0 < m := by linarith
  have hl1 : l < 1 := by linarith
  have hm1 : m < 1 := by linarith
  let L := 1 - l; let M := 1 - m; let α := 1 - 2 * l; let β := 1 - 2 * m
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα2 : α ≤ 1 / 2 := by dsimp only [α]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
  have hβα : β ≤ α := by dsimp only [α, β]; linarith
  let A : Pt := (-l, 0); let B : Pt := (0, -m); let C : Pt := (L, 0); let D : Pt := (0, M)
  let P : Pt := ((5 * α - 3) / 6, β / 3); let Q₀ : Pt := (α / 6, 2 * β / 3)
  let g : Pt := ((1 - 2 * l) / 3, (1 - 2 * m) / 3)
  have hK := Q_convex l m
  have hKc := Q_compact hl0 hl1 hm0 hm1
  -- Normalization: subtract `a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2)` so `[BCQ₀] = [CDQ₀] = 0`.
  let u₁ := triAvg h B C Q₀; let u₂ := triAvg h C D Q₀
  let dx : ℝ := (3 - 2 * α) / 18
  let dy₁ : ℝ := -(3 * m + β) / 9
  let a : Pt := ((u₁ - 3 * (u₂ - u₁) * dy₁) / dx, 3 * (u₂ - u₁))
  let h₁ : Pt → ℝ := fun x => h x - (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2))
  have hh₁ : Continuous h₁ := hh.sub (by fun_prop)
  have hdx_pos : 0 < dx := by dsimp only [dx]; linarith
  have hH₁ : ∀ x : Fin 4 → Pt, (∀ i, x i ∈ Q l m) → (∑ i, x i) = (4 : ℝ) • g → 0 ≤ ∑ i, h₁ (x i) := by
    intro x hx hs
    have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have h0 := hH x hx hs
    have hlin : ∑ i : Fin 4, (a.1 * ((x i).1 - g.1) + a.2 * ((x i).2 - g.2)) = 0 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h1, h2]; ring
    simp only [h₁, Finset.sum_sub_distrib, hlin, sub_zero]; exact h0
  have hnorm₁ : triAvg h₁ B C Q₀ = 0 ∧ triAvg h₁ C D Q₀ = 0 := by
    constructor
    · rw [triAvg_sub_linear h hh a g B C Q₀]
      have h1x : (B.1 + C.1 + Q₀.1) / 3 - g.1 = dx := by dsimp only [B, C, Q₀, g, dx, L, α]; ring
      have h1y : (B.2 + C.2 + Q₀.2) / 3 - g.2 = dy₁ := by dsimp only [B, C, Q₀, g, dy₁, β]; ring
      rw [h1x, h1y]; change u₁ - (a.1 * dx + a.2 * dy₁) = 0
      dsimp only [a]; field_simp [hdx_pos.ne']; ring
    · rw [triAvg_sub_linear h hh a g C D Q₀]
      have h2x : (C.1 + D.1 + Q₀.1) / 3 - g.1 = dx := by dsimp only [C, D, Q₀, g, dx, L, α]; ring
      have h2y : (C.2 + D.2 + Q₀.2) / 3 - g.2 = dy₁ + 1 / 3 := by dsimp only [C, D, Q₀, g, dy₁, M, β]; ring
      rw [h2x, h2y]; change u₂ - (a.1 * dx + a.2 * (dy₁ + 1 / 3)) = 0
      dsimp only [a]; field_simp [hdx_pos.ne']; ring
  -- Preserve integral over `Q l m` using `Q = ABC ∪ ACD`.
  have hQ_ac (f : Pt → ℝ) (hf : Continuous f) :
      2 * ∫ x in Q l m, f x = m * triAvg f A B C + M * triAvg f A C D := by
    have dABC : det2 A B C = m := by dsimp only [A, B, C, det2, L]; ring
    have dACD : det2 A C D = M := by dsimp only [A, C, D, det2, L, M]; ring
    have hA : A ∈ Q l m := by dsimp only [Q, A, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hB : B ∈ Q l m := by dsimp only [Q, B, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hC : C ∈ Q l m := by dsimp only [Q, C, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hD : D ∈ Q l m := by dsimp only [Q, D, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hsp := part2_cont hf (S := Q l m) (u := A) (v := C)
      (by intro he; have := congrArg Prod.fst he; simp [A, C, L] at this; linarith)
      (by rw [dABC]; positivity) (by rw [dACD]; positivity)
      (by
        ext x; constructor
        · intro ⟨e1, e2, e3, e4⟩
          by_cases hy : x.2 ≤ 0
          · left; exact (tri_mem_iff_det (by rw [dABC]; positivity)).mpr
              ⟨e1, e2, by simp [C, A, det2, L] at hy ⊢; nlinarith⟩
          · right; exact (tri_mem_iff_det (by rw [dACD]; positivity)).mpr
              ⟨by simp [A, C, det2, L] at hy ⊢; nlinarith, e3, e4⟩
        · rintro (hx | hx)
          · exact tri_subset_quad hK hA hB hC hx
          · exact tri_subset_quad hK hA hC hD hx)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dABC]; positivity)).mp hx1).2.2
        have a2 := ((tri_mem_iff_det (by rw [dACD]; positivity)).mp hx2).1
        have hneg : det2 C A x = -det2 A C x := det2_swap C A x
        linarith)
    rw [dABC, dACD] at hsp; linarith
  have hint_eq : ∫ x in Q l m, h₁ x = ∫ x in Q l m, h x := by
    have hzero : 2 * ∫ x in Q l m, (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2)) = 0 := by
      rw [hQ_ac _ (by fun_prop), triAvg_affine, triAvg_affine]
      simp [A, B, C, D, g, L, M]; ring
    have heq := integral_sub (μ := (volume : Measure Pt).restrict (Q l m))
      (hh.continuousOn.integrableOn_compact hKc)
      ((by fun_prop : Continuous fun x : Pt => a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2)).continuousOn.integrableOn_compact hKc)
    change ∫ x in Q l m, (h x - (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2))) = _
    rw [heq]; linarith
  rw [← hint_eq]
  suffices 0 ≤ 2 * ∫ x in Q l m, h₁ x by linarith
  -- Determinants of `lem:PQ`
  have dABP : det2 A B P = (α + β - 2 * α * β) / 6 := by dsimp only [A, B, P, det2, α, β]; ring
  have dDAP : det2 D A P = (α - β + 2 * α * β) / 6 := by dsimp only [D, A, P, det2, α, β, M]; ring
  have dBCP : det2 B C P = (3 - α - 2 * β + 2 * α * β) / 6 := by dsimp only [B, C, P, det2, α, β, L]; ring
  have dCDP : det2 C D P = (3 - α + 2 * β - 2 * α * β) / 6 := by dsimp only [C, D, P, det2, α, β, L, M]; ring
  have dDPQ : det2 D P Q₀ = (3 - 4 * α - β + 2 * α * β) / 12 := by dsimp only [D, P, Q₀, det2, α, β, M]; ring
  have dPBQ : det2 P B Q₀ = (3 - 4 * α + β - 2 * α * β) / 12 := by dsimp only [P, B, Q₀, det2, α, β]; ring
  have hABP : 0 < det2 A B P := by rw [dABP]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hDAP : 0 < det2 D A P := by rw [dDAP]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hBCP : 0 < det2 B C P := by rw [dBCP]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hCDP : 0 < det2 C D P := by rw [dCDP]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hDPQ : 0 < det2 D P Q₀ := by rw [dDPQ]; nlinarith only [hα0, hα2, hβ0, hβα]
  have hPBQ : 0 < det2 P B Q₀ := by rw [dPBQ]; nlinarith only [hα0, hα2, hβ0, hβα]
  -- Point memberships in `Q l m`
  have hA : A ∈ Q l m := by dsimp only [Q, A, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hB : B ∈ Q l m := by dsimp only [Q, B, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC : C ∈ Q l m := by dsimp only [Q, C, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hD : D ∈ Q l m := by dsimp only [Q, D, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hP : P ∈ Q l m := ⟨hABP.le, hBCP.le, hCDP.le, hDAP.le⟩
  have hQ₀ : Q₀ ∈ Q l m := by
    have hF : (0, β) ∈ Q l m := by
      have : ((0 : ℝ), β) = m • B + M • D := by ext <;> (simp [B, D, β, M]; try ring)
      rw [this]; exact hK hB hD hm0.le (by dsimp only [M]; linarith) (by dsimp only [M]; ring)
    have hg_mem : g ∈ Q l m := by
      have : g = (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • C + (1 / 3 : ℝ) • ((0 : ℝ), β) := by
        ext <;> simp [g, A, C, L, β] <;> ring
      have hAC : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C ∈ Q l m := hK hA hC (by norm_num) (by norm_num) (by norm_num)
      have h2 : g = (2 / 3 : ℝ) • ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C) + (1 / 3 : ℝ) • ((0 : ℝ), β) := by
        ext <;> simp [g, A, C, L, β] <;> ring
      rw [h2]; exact hK hAC hF (by norm_num) (by norm_num) (by norm_num)
    have h3 : Q₀ = (1 / 2 : ℝ) • ((0 : ℝ), β) + (1 / 2 : ℝ) • g := by ext <;> simp [Q₀, g, α, β] <;> ring
    rw [h3]; exact hK hF hg_mem (by norm_num) (by norm_num) (by norm_num)
  -- Helper for 4-row tableaux:
  have htab4 (X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ X₄ Y₄ Z₄ : Pt)
      (h1 : X₁ ∈ Q l m ∧ Y₁ ∈ Q l m ∧ Z₁ ∈ Q l m)
      (h2 : X₂ ∈ Q l m ∧ Y₂ ∈ Q l m ∧ Z₂ ∈ Q l m)
      (h3 : X₃ ∈ Q l m ∧ Y₃ ∈ Q l m ∧ Z₃ ∈ Q l m)
      (h4 : X₄ ∈ Q l m ∧ Y₄ ∈ Q l m ∧ Z₄ ∈ Q l m)
      (cX : X₁ + X₂ + X₃ + X₄ = (4 : ℝ) • g)
      (cY : Y₁ + Y₂ + Y₃ + Y₄ = (4 : ℝ) • g)
      (cZ : Z₁ + Z₂ + Z₃ + Z₄ = (4 : ℝ) • g) :
      0 ≤ triAvg h₁ X₁ Y₁ Z₁ + triAvg h₁ X₂ Y₂ Z₂ + triAvg h₁ X₃ Y₃ Z₃ + triAvg h₁ X₄ Y₄ Z₄ := by
    have ht := triAvg_tableau_n hK hh₁ hH₁ ![X₁, X₂, X₃, X₄] ![Y₁, Y₂, Y₃, Y₄] ![Z₁, Z₂, Z₃, Z₄]
      (fun i => by fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_four] using cX)
      (by simpa [Fin.sum_univ_four] using cY)
      (by simpa [Fin.sum_univ_four] using cZ)
    simpa [Fin.sum_univ_four] using ht
  -- Column sum identities
  have hACQQ : A + C + Q₀ + Q₀ = (4 : ℝ) • g := by ext <;> simp [A, C, Q₀, g, L, α, β] <;> ring
  have hBCDP : B + C + D + P = (4 : ℝ) • g := by ext <;> simp [B, C, D, P, g, L, M, α, β] <;> ring
  -- Abbreviations
  let k := 2 * ∫ x in Q l m, h₁ x
  let b := triAvg h₁ B C P
  let c := triAvg h₁ C D P
  let z := triAvg h₁ D P Q₀
  let w := triAvg h₁ P B Q₀
  let H := det2 A B P * triAvg h₁ A B P + det2 D A P * triAvg h₁ D A P
  have hswap (U V W : Pt) : triAvg h₁ U V W = triAvg h₁ U W V := triAvg_swap U V W
  have hcyc (U V W : Pt) : triAvg h₁ U V W = triAvg h₁ V W U := triAvg_cyc hh₁ U V W
  have hQBC0 : triAvg h₁ Q₀ B C = 0 := by rw [hcyc Q₀ B C]; exact hnorm₁.1
  have hQCB0 : triAvg h₁ Q₀ C B = 0 := by rw [hswap Q₀ C B]; exact hQBC0
  have hQCD0 : triAvg h₁ Q₀ C D = 0 := by rw [hcyc Q₀ C D]; exact hnorm₁.2
  have hQDC0 : triAvg h₁ Q₀ D C = 0 := by rw [hswap Q₀ D C]; exact hQCD0
  -- The 8 explicit 4-row tableaux from `prop:four`:
  have t1 : 0 ≤ triAvg h₁ A B P + b := by
    have ht := htab4 A B P C P B Q₀ C D Q₀ D C
      ⟨hA, hB, hP⟩ ⟨hC, hP, hB⟩ ⟨hQ₀, hC, hD⟩ ⟨hQ₀, hD, hC⟩
      hACQQ (by rw [← hBCDP]; abel) (by rw [← hBCDP]; abel)
    rw [hQCD0, hQDC0, add_zero, add_zero, hswap C P B, hcyc C B P, hswap B P C] at ht; exact ht
  have t2 : 0 ≤ triAvg h₁ A B P + c := by
    have ht := htab4 A B P C P D Q₀ C B Q₀ D C
      ⟨hA, hB, hP⟩ ⟨hC, hP, hD⟩ ⟨hQ₀, hC, hB⟩ ⟨hQ₀, hD, hC⟩
      hACQQ (by rw [← hBCDP]; abel) (by rw [← hBCDP]; abel)
    rw [hQCB0, hQDC0, add_zero, add_zero, hswap C P D] at ht; exact ht
  have t3 : 0 ≤ triAvg h₁ D A P + b := by
    have ht := htab4 A D P C P B Q₀ B C Q₀ C D
      ⟨hA, hD, hP⟩ ⟨hC, hP, hB⟩ ⟨hQ₀, hB, hC⟩ ⟨hQ₀, hC, hD⟩
      hACQQ (by rw [← hBCDP]; abel) (by rw [← hBCDP]; abel)
    rw [hQBC0, hQCD0, add_zero, add_zero, hcyc A D P, hswap D P A,
      hswap C P B, hcyc C B P, hswap B P C] at ht; exact ht
  have t4 : 0 ≤ triAvg h₁ D A P + c := by
    have ht := htab4 A D P C P D Q₀ B C Q₀ C B
      ⟨hA, hD, hP⟩ ⟨hC, hP, hD⟩ ⟨hQ₀, hB, hC⟩ ⟨hQ₀, hC, hB⟩
      hACQQ (by rw [← hBCDP]; abel) (by rw [← hBCDP]; abel)
    rw [hQBC0, hQCB0, add_zero, add_zero, hcyc A D P, hswap D P A, hswap C P D] at ht; exact ht
  have t5 : 0 ≤ triAvg h₁ A B C + b + z := by
    have ht := htab4 A B C C P B Q₀ C D Q₀ D P
      ⟨hA, hB, hC⟩ ⟨hC, hP, hB⟩ ⟨hQ₀, hC, hD⟩ ⟨hQ₀, hD, hP⟩
      hACQQ (by rw [← hBCDP]; abel) (by rw [← hBCDP]; abel)
    rw [hQCD0, add_zero, hswap C P B, hcyc C B P, hswap B P C, hcyc Q₀ D P] at ht; exact ht
  have t6 : 0 ≤ triAvg h₁ A C D + b + z := by
    have ht := htab4 A C D C P B Q₀ B C Q₀ D P
      ⟨hA, hC, hD⟩ ⟨hC, hP, hB⟩ ⟨hQ₀, hB, hC⟩ ⟨hQ₀, hD, hP⟩
      hACQQ (by rw [← hBCDP]; abel) (by rw [← hBCDP]; abel)
    rw [hQBC0, add_zero, hswap C P B, hcyc C B P, hswap B P C, hcyc Q₀ D P] at ht; exact ht
  have t7 : 0 ≤ triAvg h₁ A B C + c + w := by
    have ht := htab4 A B C C D P Q₀ P B Q₀ C D
      ⟨hA, hB, hC⟩ ⟨hC, hD, hP⟩ ⟨hQ₀, hP, hB⟩ ⟨hQ₀, hC, hD⟩
      hACQQ (by rw [← hBCDP]; abel) (by rw [← hBCDP]; abel)
    rw [hQCD0, add_zero, hcyc Q₀ P B] at ht; exact ht
  have t8 : 0 ≤ triAvg h₁ A C D + c + w := by
    have ht := htab4 A C D C D P Q₀ B C Q₀ P B
      ⟨hA, hC, hD⟩ ⟨hC, hD, hP⟩ ⟨hQ₀, hB, hC⟩ ⟨hQ₀, hP, hB⟩
      hACQQ (by rw [← hBCDP]; abel) (by rw [← hBCDP]; abel)
    rw [hQBC0, add_zero, hcyc Q₀ P B] at ht; exact ht
  -- Combine with the two partitions of `Q l m`!
  have hQ_ac1 : k = m * triAvg h₁ A B C + M * triAvg h₁ A C D := hQ_ac h₁ hh₁
  have hz_ge : -k - b ≤ z := by
    have hMsum : m + M = 1 := by dsimp only [M]; ring
    nlinarith only [hQ_ac1, t5, t6, hm0, hMsum, show 0 < M by dsimp only [M]; linarith]
  have hw_ge : -k - c ≤ w := by
    have hMsum : m + M = 1 := by dsimp only [M]; ring
    nlinarith only [hQ_ac1, t7, t8, hm0, hMsum, show 0 < M by dsimp only [M]; linarith]
  have hpart1 : k = H + det2 B C P * b + det2 C D P * c := by
    have hs := quad_star_part hl0 hl1 hm0 hm1 hh₁ hABP hBCP hCDP hDAP
    dsimp only [k, H, b, c]; linarith
  have hpart2 : k = H + det2 D P Q₀ * z + det2 P B Q₀ * w := by
    have hf := quad4_BCDP_fan hl0 hlm hm2 hl_lt hl4 hh₁
    dsimp only at hf
    rw [hnorm₁.1, hnorm₁.2, mul_zero, mul_zero, zero_add, zero_add] at hf
    dsimp only [b, c, z, w] at hpart1 ⊢
    linarith
  have h3H : -α * min b c ≤ 3 * H := by
    have h1 : -min b c ≤ triAvg h₁ A B P := by
      rcases le_total b c with hbc | hcb
      · rw [min_eq_left hbc]; linarith
      · rw [min_eq_right hcb]; linarith
    have h2 : -min b c ≤ triAvg h₁ D A P := by
      rcases le_total b c with hbc | hcb
      · rw [min_eq_left hbc]; linarith
      · rw [min_eq_right hcb]; linarith
    have m1 : det2 A B P * (-min b c) ≤ det2 A B P * triAvg h₁ A B P :=
      mul_le_mul_of_nonneg_left h1 hABP.le
    have m2 : det2 D A P * (-min b c) ≤ det2 D A P * triAvg h₁ D A P :=
      mul_le_mul_of_nonneg_left h2 hDAP.le
    have hsum : det2 A B P + det2 D A P = α / 3 := by rw [dABP, dDAP]; ring
    have hcomb : (det2 A B P + det2 D A P) * (-min b c) = -α / 3 * min b c := by
      rw [hsum]; ring
    dsimp only [H]
    linarith
  have hcB : det2 B C P - 2 * det2 D P Q₀ = (3 * α - β) / 6 := by rw [dBCP, dDPQ]; ring
  have hcC : det2 C D P - 2 * det2 P B Q₀ = (3 * α + β) / 6 := by rw [dCDP, dPBQ]; ring
  have hcB_nn : 0 ≤ det2 B C P - 2 * det2 D P Q₀ := by rw [hcB]; linarith
  have hcC_nn : 0 ≤ det2 C D P - 2 * det2 P B Q₀ := by rw [hcC]; linarith
  have hmin_b : min b c ≤ b := min_le_left b c
  have hmin_c : min b c ≤ c := min_le_right b c
  have hsum_coeff : (det2 B C P - 2 * det2 D P Q₀) + (det2 C D P - 2 * det2 P B Q₀) = α := by
    rw [hcB, hcC]; ring
  have mz : 2 * det2 D P Q₀ * (-k - b) ≤ 2 * det2 D P Q₀ * z :=
    mul_le_mul_of_nonneg_left hz_ge (by linarith [hDPQ])
  have mw : 2 * det2 P B Q₀ * (-k - c) ≤ 2 * det2 P B Q₀ * w :=
    mul_le_mul_of_nonneg_left hw_ge (by linarith [hPBQ])
  have mb : (det2 B C P - 2 * det2 D P Q₀) * min b c ≤ (det2 B C P - 2 * det2 D P Q₀) * b :=
    mul_le_mul_of_nonneg_left hmin_b hcB_nn
  have mc : (det2 C D P - 2 * det2 P B Q₀) * min b c ≤ (det2 C D P - 2 * det2 P B Q₀) * c :=
    mul_le_mul_of_nonneg_left hmin_c hcC_nn
  have hmin_sum : (det2 B C P - 2 * det2 D P Q₀) * min b c +
      (det2 C D P - 2 * det2 P B Q₀) * min b c = α * min b c := by
    rw [← add_mul, hsum_coeff]
  have hck : 0 ≤ (3 + 2 * det2 D P Q₀ + 2 * det2 P B Q₀) * k := by
    have h1 : 3 * k = 3 * H + (det2 B C P * b + det2 C D P * c) +
        (2 * det2 D P Q₀ * z + 2 * det2 P B Q₀ * w) := by linarith [hpart1, hpart2]
    have h2 : (3 + 2 * det2 D P Q₀ + 2 * det2 P B Q₀) * k -
        (3 * H + (det2 B C P - 2 * det2 D P Q₀) * b + (det2 C D P - 2 * det2 P B Q₀) * c) =
        (2 * det2 D P Q₀ * z - 2 * det2 D P Q₀ * (-k - b)) +
        (2 * det2 P B Q₀ * w - 2 * det2 P B Q₀ * (-k - c)) := by
      linear_combination h1
    linarith
  have hpos_coeff : 0 < 3 + 2 * det2 D P Q₀ + 2 * det2 P B Q₀ := by linarith [hDPQ, hPBQ]
  exact nonneg_of_mul_nonneg_right hck hpos_coeff

/-! ## Section 4: Order 5 for Small Reflected Triangle (`prop:five`, `0 ≤ β ≤ α ≤ 1/5`) -/

set_option maxHeartbeats 600000 in
/-- Grunspan's Proposition 5 (`prop:five`): for `0 ≤ β ≤ α ≤ 1/5` (`2/5 ≤ l ≤ m ≤ 1/2`),
every continuous `h` nonnegative on centered 5-tuples has `0 ≤ ∫_{Q l m} h`. -/
lemma quad_dual_small_five {l m : ℝ} (hl5 : 2 / 5 ≤ l) (hlm : l ≤ m) (hm2 : m ≤ 1 / 2)
    {h : Pt → ℝ} (hh : Continuous h)
    (hH : ∀ x : Fin 5 → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (5 : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) :
    0 ≤ ∫ x in Q l m, h x := by
  have hl0 : 0 < l := by linarith
  have hm0 : 0 < m := by linarith
  have hl1 : l < 1 := by linarith
  have hm1 : m < 1 := by linarith
  let L := 1 - l; let M := 1 - m; let α := 1 - 2 * l; let β := 1 - 2 * m
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hα5 : α ≤ 1 / 5 := by dsimp only [α]; linarith
  have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
  have hβα : β ≤ α := by dsimp only [α, β]; linarith
  let A : Pt := (-l, 0); let B : Pt := (0, -m); let C : Pt := (L, 0); let D : Pt := (0, M)
  let g : Pt := ((1 - 2 * l) / 3, (1 - 2 * m) / 3)
  let S : Pt := (2 * α / 3, 2 * β / 3)
  have hK := Q_convex l m
  have hKc := Q_compact hl0 hl1 hm0 hm1
  -- Normalization: `[ABC] = [ACD]` and `[ABD] = [BCD]`.
  let a : Pt := (3 * (triAvg h B C D - triAvg h A B D), 3 * (triAvg h A C D - triAvg h A B C))
  let h₁ : Pt → ℝ := fun x => h x - (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2))
  have hh₁ : Continuous h₁ := hh.sub (by fun_prop)
  have hH₁ : ∀ x : Fin 5 → Pt, (∀ i, x i ∈ Q l m) → (∑ i, x i) = (5 : ℝ) • g → 0 ≤ ∑ i, h₁ (x i) := by
    intro x hx hs
    have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have h0 := hH x hx hs
    have hlin : ∑ i : Fin 5, (a.1 * ((x i).1 - g.1) + a.2 * ((x i).2 - g.2)) = 0 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h1, h2]; ring
    simp only [h₁, Finset.sum_sub_distrib, hlin, sub_zero]; exact h0
  have hA : A ∈ Q l m := by dsimp only [Q, A, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hB : B ∈ Q l m := by dsimp only [Q, B, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC : C ∈ Q l m := by dsimp only [Q, C, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hD : D ∈ Q l m := by dsimp only [Q, D, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  -- Both diagonal splits of `Q l m`:
  have hQ_ac (f : Pt → ℝ) (hf : Continuous f) :
      2 * ∫ x in Q l m, f x = m * triAvg f A B C + M * triAvg f A C D := by
    have dABC : det2 A B C = m := by dsimp only [A, B, C, det2, L]; ring
    have dACD : det2 A C D = M := by dsimp only [A, C, D, det2, L, M]; ring
    have hsp := part2_cont hf (S := Q l m) (u := A) (v := C)
      (by intro he; have := congrArg Prod.fst he; simp [A, C, L] at this; linarith)
      (by rw [dABC]; positivity) (by rw [dACD]; positivity)
      (by
        ext x; constructor
        · intro ⟨e1, e2, e3, e4⟩
          by_cases hy : x.2 ≤ 0
          · left; exact (tri_mem_iff_det (by rw [dABC]; positivity)).mpr
              ⟨e1, e2, by simp [C, A, det2, L] at hy ⊢; nlinarith⟩
          · right; exact (tri_mem_iff_det (by rw [dACD]; positivity)).mpr
              ⟨by simp [A, C, det2, L] at hy ⊢; nlinarith, e3, e4⟩
        · rintro (hx | hx)
          · exact tri_subset_quad hK hA hB hC hx
          · exact tri_subset_quad hK hA hC hD hx)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dABC]; positivity)).mp hx1).2.2
        have a2 := ((tri_mem_iff_det (by rw [dACD]; positivity)).mp hx2).1
        have hneg : det2 C A x = -det2 A C x := det2_swap C A x
        linarith)
    rw [dABC, dACD] at hsp; linarith
  have hQ_bd (f : Pt → ℝ) (hf : Continuous f) :
      2 * ∫ x in Q l m, f x = l * triAvg f A B D + L * triAvg f B C D := by
    have dABD : det2 A B D = l := by dsimp only [A, B, D, det2, M]; ring
    have dBCD : det2 B C D = L := by dsimp only [B, C, D, det2, L, M]; ring
    have hsp := part2_cont hf (S := Q l m) (u := B) (v := D)
      (by intro he; have := congrArg Prod.snd he; simp [B, D] at this; linarith)
      (by rw [dABD]; positivity) (by rw [dBCD]; positivity)
      (by
        ext x; constructor
        · intro ⟨e1, e2, e3, e4⟩
          by_cases hx0 : x.1 ≤ 0
          · left; exact (tri_mem_iff_det (by rw [dABD]; positivity)).mpr
              ⟨e1, by simp [B, D, det2, M] at hx0 ⊢; nlinarith, e4⟩
          · right; exact (tri_mem_iff_det (by rw [dBCD]; positivity)).mpr
              ⟨e2, e3, by simp [D, B, det2, M] at hx0 ⊢; nlinarith⟩
        · rintro (hx | hx)
          · exact tri_subset_quad hK hA hB hD hx
          · exact tri_subset_quad hK hB hC hD hx)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dABD]; positivity)).mp hx1).2.1
        have a2 := ((tri_mem_iff_det (by rw [dBCD]; positivity)).mp hx2).2.2
        have hneg : det2 D B x = -det2 B D x := det2_swap D B x
        linarith)
    rw [dABD, dBCD] at hsp; linarith
  have hint_eq : ∫ x in Q l m, h₁ x = ∫ x in Q l m, h x := by
    have hzero : 2 * ∫ x in Q l m, (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2)) = 0 := by
      rw [hQ_ac _ (by fun_prop), triAvg_affine, triAvg_affine]
      simp [A, B, C, D, g, L, M]; ring
    have heq := integral_sub (μ := (volume : Measure Pt).restrict (Q l m))
      (hh.continuousOn.integrableOn_compact hKc)
      ((by fun_prop : Continuous fun x : Pt => a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2)).continuousOn.integrableOn_compact hKc)
    change ∫ x in Q l m, (h x - (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2))) = _
    rw [heq]; linarith
  rw [← hint_eq]
  suffices 0 ≤ 2 * ∫ x in Q l m, h₁ x by linarith
  let k := 2 * ∫ x in Q l m, h₁ x
  have hABC_ACD : triAvg h₁ A B C = triAvg h₁ A C D := by
    rw [triAvg_sub_linear h hh a g A B C, triAvg_sub_linear h hh a g A C D]
    simp only [A, B, C, D, a, g, L, M]; ring
  have hABD_BCD : triAvg h₁ A B D = triAvg h₁ B C D := by
    rw [triAvg_sub_linear h hh a g A B D, triAvg_sub_linear h hh a g B C D]
    simp only [A, B, C, D, a, g, L, M]; ring
  have hk_ABC : triAvg h₁ A B C = k := by
    have := hQ_ac h₁ hh₁; rw [← hABC_ACD] at this; dsimp only [k, M] at *; linarith
  have hk_ACD : triAvg h₁ A C D = k := by rw [← hABC_ACD]; exact hk_ABC
  have hk_ABD : triAvg h₁ A B D = k := by
    have := hQ_bd h₁ hh₁; rw [← hABD_BCD] at this; dsimp only [k, L] at *; linarith
  have hk_BCD : triAvg h₁ B C D = k := by rw [← hABD_BCD]; exact hk_ABD
  -- Sector areas around `S = 2g`: `0 < d_i ≤ 1/3` (`lem:S`).
  have dABS : det2 A B S = (3 + α + β - 5 * α * β) / 12 := by dsimp only [A, B, S, det2, α, β]; ring
  have dBCS : det2 B C S = (3 - α + β + 5 * α * β) / 12 := by dsimp only [B, C, S, det2, α, β, L]; ring
  have dCDS : det2 C D S = (3 - α - β - 5 * α * β) / 12 := by dsimp only [C, D, S, det2, α, β, L, M]; ring
  have dDAS : det2 D A S = (3 + α - β + 5 * α * β) / 12 := by dsimp only [D, A, S, det2, α, β, M]; ring
  have hABS_pos : 0 < det2 A B S := by rw [dABS]; nlinarith only [hα0, hα5, hβ0, hβα]
  have hBCS_pos : 0 < det2 B C S := by rw [dBCS]; nlinarith only [hα0, hα5, hβ0, hβα]
  have hCDS_pos : 0 < det2 C D S := by rw [dCDS]; nlinarith only [hα0, hα5, hβ0, hβα]
  have hDAS_pos : 0 < det2 D A S := by rw [dDAS]; nlinarith only [hα0, hα5, hβ0, hβα]
  have hABS_le : det2 A B S ≤ 1 / 3 := by rw [dABS]; nlinarith only [hα0, hα5, hβ0, hβα]
  have hBCS_le : det2 B C S ≤ 1 / 3 := by rw [dBCS]; nlinarith only [hα0, hα5, hβ0, hβα]
  have hCDS_le : det2 C D S ≤ 1 / 3 := by rw [dCDS]; nlinarith only [hα0, hα5, hβ0, hβα]
  have hDAS_le : det2 D A S ≤ 1 / 3 := by rw [dDAS]; nlinarith only [hα0, hα5, hβ0, hβα]
  have hsum_d : det2 A B S + det2 B C S + det2 C D S + det2 D A S = 1 := by
    rw [dABS, dBCS, dCDS, dDAS]; ring
  have hS : S ∈ Q l m := ⟨hABS_pos.le, hBCS_pos.le, hCDS_pos.le, hDAS_pos.le⟩
  have h5g : A + B + C + D + S = (5 : ℝ) • g := by ext <;> simp [A, B, C, D, S, g, α, β, L, M] <;> ring
  -- 5-row cyclic tableau helper:
  have htab5 (X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ X₄ Y₄ Z₄ X₅ Y₅ Z₅ : Pt)
      (h1 : X₁ ∈ Q l m ∧ Y₁ ∈ Q l m ∧ Z₁ ∈ Q l m)
      (h2 : X₂ ∈ Q l m ∧ Y₂ ∈ Q l m ∧ Z₂ ∈ Q l m)
      (h3 : X₃ ∈ Q l m ∧ Y₃ ∈ Q l m ∧ Z₃ ∈ Q l m)
      (h4 : X₄ ∈ Q l m ∧ Y₄ ∈ Q l m ∧ Z₄ ∈ Q l m)
      (h5 : X₅ ∈ Q l m ∧ Y₅ ∈ Q l m ∧ Z₅ ∈ Q l m)
      (cX : X₁ + X₂ + X₃ + X₄ + X₅ = (5 : ℝ) • g)
      (cY : Y₁ + Y₂ + Y₃ + Y₄ + Y₅ = (5 : ℝ) • g)
      (cZ : Z₁ + Z₂ + Z₃ + Z₄ + Z₅ = (5 : ℝ) • g) :
      0 ≤ triAvg h₁ X₁ Y₁ Z₁ + triAvg h₁ X₂ Y₂ Z₂ + triAvg h₁ X₃ Y₃ Z₃ +
          triAvg h₁ X₄ Y₄ Z₄ + triAvg h₁ X₅ Y₅ Z₅ := by
    have ht := triAvg_tableau_n hK hh₁ hH₁
      ![X₁, X₂, X₃, X₄, X₅] ![Y₁, Y₂, Y₃, Y₄, Y₅] ![Z₁, Z₂, Z₃, Z₄, Z₅]
      (fun i => by fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_five] using cX)
      (by simpa [Fin.sum_univ_five] using cY)
      (by simpa [Fin.sum_univ_five] using cZ)
    simpa [Fin.sum_univ_five] using ht
  let u₁ := triAvg h₁ A B S
  let u₂ := triAvg h₁ B C S
  let u₃ := triAvg h₁ C D S
  let u₄ := triAvg h₁ D A S
  have hswap (U V W : Pt) : triAvg h₁ U V W = triAvg h₁ U W V := triAvg_swap U V W
  have hcyc (U V W : Pt) : triAvg h₁ U V W = triAvg h₁ V W U := triAvg_cyc hh₁ U V W
  -- Four cyclic tableaux, omitting each of `u₃`, `u₄`, `u₁`, `u₂` in turn:
  have hom3 : 0 ≤ 2 * k + u₁ + u₂ + u₄ := by
    have ht := htab5 A S B S B C B C D C D A D A S
      ⟨hA, hS, hB⟩ ⟨hS, hB, hC⟩ ⟨hB, hC, hD⟩ ⟨hC, hD, hA⟩ ⟨hD, hA, hS⟩
      (by rw [← h5g]; abel) (by rw [← h5g]; abel) (by rw [← h5g]; abel)
    rw [hswap A S B, hcyc S B C, hk_BCD, show triAvg h₁ C D A = k by rw [hcyc C D A, hcyc D A C]; exact hk_ACD] at ht
    dsimp only [u₁, u₂, u₄]; linarith
  have hom4 : 0 ≤ 2 * k + u₁ + u₂ + u₃ := by
    have ht := htab5 B S C S C D C D A D A B A B S
      ⟨hB, hS, hC⟩ ⟨hS, hC, hD⟩ ⟨hC, hD, hA⟩ ⟨hD, hA, hB⟩ ⟨hA, hB, hS⟩
      (by rw [← h5g]; abel) (by rw [← h5g]; abel) (by rw [← h5g]; abel)
    rw [hswap B S C, hcyc S C D,
      show triAvg h₁ C D A = k by rw [hcyc C D A, hcyc D A C]; exact hk_ACD,
      show triAvg h₁ D A B = k by rw [hcyc D A B]; exact hk_ABD] at ht
    dsimp only [u₁, u₂, u₃]; linarith
  have hom1 : 0 ≤ 2 * k + u₂ + u₃ + u₄ := by
    have ht := htab5 C S D S D A D A B A B C B C S
      ⟨hC, hS, hD⟩ ⟨hS, hD, hA⟩ ⟨hD, hA, hB⟩ ⟨hA, hB, hC⟩ ⟨hB, hC, hS⟩
      (by rw [← h5g]; abel) (by rw [← h5g]; abel) (by rw [← h5g]; abel)
    rw [hswap C S D, hcyc S D A,
      show triAvg h₁ D A B = k by rw [hcyc D A B]; exact hk_ABD, hk_ABC] at ht
    dsimp only [u₂, u₃, u₄]; linarith
  have hom2 : 0 ≤ 2 * k + u₁ + u₃ + u₄ := by
    have ht := htab5 D S A S A B A B C B C D C D S
      ⟨hD, hS, hA⟩ ⟨hS, hA, hB⟩ ⟨hA, hB, hC⟩ ⟨hB, hC, hD⟩ ⟨hC, hD, hS⟩
      (by rw [← h5g]; abel) (by rw [← h5g]; abel) h5g
    rw [hswap D S A, hcyc S A B, hk_ABC, hk_BCD] at ht
    dsimp only [u₁, u₃, u₄]; linarith
  have hpart : k = det2 A B S * u₁ + det2 B C S * u₂ + det2 C D S * u₃ + det2 D A S * u₄ :=
    quad_star_part hl0 hl1 hm0 hm1 hh₁ hABS_pos hBCS_pos hCDS_pos hDAS_pos
  -- Elementary 4-weight lemma: if `0 < d_i ≤ 1/3`, `∑ d_i = 1`, and omitting the largest `u_i`
  -- gives `sum of remaining three ≥ -2k`, then `k ≥ -2k/3`, hence `k ≥ 0`.
  have hstep (a₁ a₂ a₃ a₄ w₁ w₂ w₃ w₄ : ℝ)
      (hw1 : w₁ ≤ 1 / 3) (hw2 : w₂ ≤ 1 / 3) (hw3 : w₃ ≤ 1 / 3) (hw4 : 0 ≤ w₄)
      (hws : w₁ + w₂ + w₃ + w₄ = 1)
      (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄)
      (hsum : 0 ≤ 2 * k + a₁ + a₂ + a₃)
      (hk_eq : k = w₁ * a₁ + w₂ * a₂ + w₃ * a₃ + w₄ * a₄) : 0 ≤ k := by
    have h1 : k ≥ a₃ - w₁ * (a₃ - a₁) - w₂ * (a₃ - a₂) := by
      have hid : w₁ * a₁ + w₂ * a₂ + w₃ * a₃ + w₄ * a₄ - (a₃ - w₁ * (a₃ - a₁) - w₂ * (a₃ - a₂)) =
          w₄ * (a₄ - a₃) + (w₁ + w₂ + w₃ + w₄ - 1) * a₃ := by ring
      have h0 : w₁ + w₂ + w₃ + w₄ - 1 = 0 := by linarith
      rw [h0, zero_mul, add_zero] at hid
      nlinarith only [hk_eq, hid, hw4, h34]
    have h2 : a₃ - w₁ * (a₃ - a₁) - w₂ * (a₃ - a₂) ≥ (a₁ + a₂ + a₃) / 3 := by
      nlinarith only [hw1, hw2, h12, h23]
    linarith
  -- Sort `(u₁, u₂, u₃, u₄)` by total order (4! = 24 tiny branches handled via a clean helper).
  have h3sort (a₁ a₂ a₃ a₄ w₁ w₂ w₃ w₄ : ℝ)
      (hw1 : w₁ ≤ 1 / 3) (hw2 : w₂ ≤ 1 / 3) (hw3 : w₃ ≤ 1 / 3) (hw4 : 0 ≤ w₄)
      (hws : w₁ + w₂ + w₃ + w₄ = 1)
      (hm1 : a₁ ≤ a₄) (hm2 : a₂ ≤ a₄) (hm3 : a₃ ≤ a₄)
      (hsum : 0 ≤ 2 * k + a₁ + a₂ + a₃)
      (hk_eq : k = w₁ * a₁ + w₂ * a₂ + w₃ * a₃ + w₄ * a₄) : 0 ≤ k := by
    rcases le_total a₁ a₂ with h12 | h21
    · rcases le_total a₂ a₃ with h23 | h32
      · exact hstep a₁ a₂ a₃ a₄ w₁ w₂ w₃ w₄ hw1 hw2 hw3 hw4 hws h12 h23 hm3 hsum hk_eq
      · rcases le_total a₁ a₃ with h13 | h31
        · exact hstep a₁ a₃ a₂ a₄ w₁ w₃ w₂ w₄ hw1 hw3 hw2 hw4 (by linarith) h13 h32 hm2 (by linarith) (by linarith)
        · exact hstep a₃ a₁ a₂ a₄ w₃ w₁ w₂ w₄ hw3 hw1 hw2 hw4 (by linarith) h31 h12 hm2 (by linarith) (by linarith)
    · rcases le_total a₁ a₃ with h13 | h31
      · exact hstep a₂ a₁ a₃ a₄ w₂ w₁ w₃ w₄ hw2 hw1 hw3 hw4 (by linarith) h21 h13 hm3 (by linarith) (by linarith)
      · rcases le_total a₂ a₃ with h23 | h32
        · exact hstep a₂ a₃ a₁ a₄ w₂ w₃ w₁ w₄ hw2 hw3 hw1 hw4 (by linarith) h23 h31 hm1 (by linarith) (by linarith)
        · exact hstep a₃ a₂ a₁ a₄ w₃ w₂ w₁ w₄ hw3 hw2 hw1 hw4 (by linarith) h32 h21 hm1 (by linarith) (by linarith)
  -- Pick the maximum among `u₁, u₂, u₃, u₄`:
  rcases le_total u₁ u₂ with h12 | h21 <;> rcases le_total u₃ u₄ with h34 | h43
  · rcases le_total u₂ u₄ with h24 | h42
    · exact h3sort u₁ u₂ u₃ u₄ _ _ _ _ hABS_le hBCS_le hCDS_le hDAS_pos.le hsum_d (h12.trans h24) h24 h34 hom4 hpart
    · exact h3sort u₁ u₃ u₄ u₂ _ _ _ _ hABS_le hCDS_le hDAS_le hBCS_pos.le (by linarith) h12 (h34.trans h42) h42 hom2 (by linarith)
  · rcases le_total u₂ u₃ with h23 | h32
    · exact h3sort u₁ u₂ u₄ u₃ _ _ _ _ hABS_le hBCS_le hDAS_le hCDS_pos.le (by linarith) (h12.trans h23) h23 h43 hom3 (by linarith)
    · exact h3sort u₁ u₃ u₄ u₂ _ _ _ _ hABS_le hCDS_le hDAS_le hBCS_pos.le (by linarith) h12 h32 (h43.trans h32) hom2 (by linarith)
  · rcases le_total u₁ u₄ with h14 | h41
    · exact h3sort u₁ u₂ u₃ u₄ _ _ _ _ hABS_le hBCS_le hCDS_le hDAS_pos.le hsum_d h14 (h21.trans h14) h34 hom4 hpart
    · exact h3sort u₂ u₃ u₄ u₁ _ _ _ _ hBCS_le hCDS_le hDAS_le hABS_pos.le (by linarith) h21 (h34.trans h41) h41 hom1 (by linarith)
  · rcases le_total u₁ u₃ with h13 | h31
    · exact h3sort u₁ u₂ u₄ u₃ _ _ _ _ hABS_le hBCS_le hDAS_le hCDS_pos.le (by linarith) h13 (h21.trans h13) h43 hom3 (by linarith)
    · exact h3sort u₂ u₃ u₄ u₁ _ _ _ _ hBCS_le hCDS_le hDAS_le hABS_pos.le (by linarith) h21 h31 (h43.trans h31) hom1 (by linarith)

/-! ## Section 5: Symmetry Reduction and Complete Solution for All `n ≥ 3` -/

/-- General symmetry reduction for `Q l m` at any order `n`: reduces arbitrary
`0 < l, m < 1` to the canonical sector `0 < l ≤ m ≤ 1/2` (i.e. `0 ≤ β ≤ α < 1`). -/
lemma quad_dual_symm {n : ℕ}
    (hcanon : ∀ {l m : ℝ}, 0 < l → l ≤ m → m ≤ 1 / 2 →
      ∀ {h : Pt → ℝ}, Continuous h →
      (∀ x : Fin n → Pt, (∀ i, x i ∈ Q l m) →
        (∑ i, x i) = (n : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) →
      0 ≤ ∫ x in Q l m, h x) :
    ∀ {l m : ℝ}, 0 < l → l < 1 → 0 < m → m < 1 →
      ∀ {h : Pt → ℝ}, Continuous h →
      (∀ x : Fin n → Pt, (∀ i, x i ∈ Q l m) →
        (∑ i, x i) = (n : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) →
      0 ≤ ∫ x in Q l m, h x := by
  -- Step 1: reduce `l, m ≤ 1/2` to `l ≤ m ≤ 1/2` via `(x, y) ↦ (y, x)`.
  have hle_half : ∀ {l m : ℝ}, 0 < l → l ≤ 1 / 2 → 0 < m → m ≤ 1 / 2 →
      ∀ {h : Pt → ℝ}, Continuous h →
      (∀ x : Fin n → Pt, (∀ i, x i ∈ Q l m) →
        (∑ i, x i) = (n : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) →
      0 ≤ ∫ x in Q l m, h x := by
    intro l m hl0 hl2 hm0 hm2 h hh hH
    rcases le_total l m with hlm | hml
    · exact hcanon hl0 hlm hm2 hh hH
    · have hswap_mp : MeasurePreserving (Prod.swap : Pt → Pt) (volume : Measure Pt) volume :=
        Measure.measurePreserving_swap
      have hswap_Q : (Prod.swap : Pt → Pt) ⁻¹' Q l m = Q m l := by
        ext ⟨x, y⟩; simp only [Q, Prod.swap, mem_preimage, mem_ofPred_eq, det2]
        constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hres := hcanon hm0 hml hl2 (hh.comp continuous_swap) (fun x hx hs =>
        hH (fun i => (x i).swap) (fun i => by rw [← mem_preimage, hswap_Q]; exact hx i) (by
          have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
          simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
          ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_swap, Prod.snd_swap,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> [exact h2; exact h1]))
      have heq := hswap_mp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding h (Q l m)
      rw [hswap_Q] at heq; rwa [← heq]
  -- Step 2: reduce `m ≤ 1/2` via `x ↦ -x`.
  have hm_half : ∀ {l m : ℝ}, 0 < l → l < 1 → 0 < m → m ≤ 1 / 2 →
      ∀ {h : Pt → ℝ}, Continuous h →
      (∀ x : Fin n → Pt, (∀ i, x i ∈ Q l m) →
        (∑ i, x i) = (n : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) →
      0 ≤ ∫ x in Q l m, h x := by
    intro l m hl0 hl1 hm0 hm2 h hh hH
    by_cases hl2 : l ≤ 1 / 2
    · exact hle_half hl0 hl2 hm0 hm2 hh hH
    · let L := 1 - l
      let flipx : Pt → Pt := fun p => (-p.1, p.2)
      have hmp : MeasurePreserving flipx (volume : Measure Pt) volume :=
        (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
      have hQ : flipx ⁻¹' Q l m = Q L m := by
        ext ⟨x, y⟩; simp only [Q, flipx, mem_preimage, mem_ofPred_eq, det2, L]
        constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hres := hle_half (show 0 < L by dsimp only [L]; linarith)
        (show L ≤ 1 / 2 by dsimp only [L]; linarith) hm0 hm2
        (hh.comp (continuous_fst.neg.prodMk continuous_snd))
        (fun x hx hs => hH (fun i => flipx (x i))
          (fun i => by rw [← mem_preimage, hQ]; exact hx i) (by
            have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
            simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
            ext
            · simp only [flipx, Prod.fst_sum, Finset.sum_neg_distrib, Prod.smul_fst, smul_eq_mul]
              rw [h1]; dsimp only [L]; ring
            · simp only [flipx, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]; exact h2))
      have heq := hmp.setIntegral_preimage_emb
        (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).measurableEmbedding h (Q l m)
      rw [hQ] at heq; rwa [← heq]
  -- Step 3: reduce arbitrary `m < 1` via `y ↦ -y`.
  intro l m hl0 hl1 hm0 hm1 h hh hH
  by_cases hm2 : m ≤ 1 / 2
  · exact hm_half hl0 hl1 hm0 hm2 hh hH
  · let M := 1 - m
    let flipy : Pt → Pt := fun p => (p.1, -p.2)
    have hmp : MeasurePreserving flipy (volume : Measure Pt) volume :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    have hQ : flipy ⁻¹' Q l m = Q l M := by
      ext ⟨x, y⟩; simp only [Q, flipy, mem_preimage, mem_ofPred_eq, det2, M]
      constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hres := hm_half hl0 hl1 (show 0 < M by dsimp only [M]; linarith)
      (show M ≤ 1 / 2 by dsimp only [M]; linarith)
      (hh.comp (continuous_fst.prodMk continuous_snd.neg))
      (fun x hx hs => hH (fun i => flipy (x i))
        (fun i => by rw [← mem_preimage, hQ]; exact hx i) (by
          have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
          simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
          ext
          · simp only [flipy, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]; exact h1
          · simp only [flipy, Prod.snd_sum, Finset.sum_neg_distrib, Prod.smul_snd, smul_eq_mul]
            rw [h2]; dsimp only [M]; ring))
    have heq := hmp.setIntegral_preimage_emb
      (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.neg ℝ)).measurableEmbedding h (Q l m)
    rw [hQ] at heq; rwa [← heq]

/-- General bridge from scalar dual on `Q l m` to `Exact n` on any invertible
affine image of `Q l m` in `V 2`. -/
lemma quad_exact_of_dual {n : ℕ} (hn : 0 < n) {l m : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (hdual : ∀ {h : Pt → ℝ}, Continuous h →
      (∀ x : Fin n → Pt, (∀ i, x i ∈ Q l m) →
        (∑ i, x i) = (n : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) →
      0 ≤ ∫ x in Q l m, h x)
    (e : Pt ≃L[ℝ] V 2) (z : V 2) :
    Exact n ((fun p => z + e p) '' Q l m) := by
  let K := (fun p => z + e p) '' Q l m
  have hk0 : IsConvexBody (e '' Q l m) := (Q_body hl0 hl1 hm0 hm1).image e
  have hk : IsConvexBody K := by
    have := body_translate hk0 z; rwa [image_image] at this
  apply scalar_exact hk hn
  intro f hf
  have hne : (fixedSum n K (n • center K)).Nonempty :=
    ⟨fun _ => center K, fun _ => center_mem hk, by simp⟩
  obtain ⟨p, hp, hmin⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne
    (show Continuous (fun x : Fin n → V 2 => ∑ i, f (x i)) from
      continuous_finsetSum _ fun i _ => hf.comp (continuous_apply i)).continuousOn
  refine ⟨p, hp, ?_⟩
  let val := ∑ i, f (p i)
  let h : Pt → ℝ := fun x => f (z + e x) - val / (n : ℝ)
  have hh : Continuous h := (hf.comp (continuous_const.add e.continuous)).sub continuous_const
  have hlaw : (uniform (volume : Measure Pt) (Q l m)).map (fun x => z + e x) = uniformOn K := by
    have : (fun x : Pt => z + e x) = (fun y => z + y) ∘ e := rfl
    rw [this, ← Measure.map_map (by fun_prop : Measurable fun y : V 2 => z + y) e.continuous.measurable,
      uniform_image (Q_body hl0 hl1 hm0 hm1) (volume : Measure Pt) volume e]
    change (uniformOn (e '' Q l m)).map (fun y => z + y) = uniformOn K
    rw [translate_uniform hk0 z]; simp [K, image_image]
  have : IsProbabilityMeasure (uniform (volume : Measure Pt) (Q l m)) :=
    (Q_body hl0 hl1 hm0 hm1).prob (volume : Measure Pt)
  have hQ_ne : (volume : Measure Pt) (Q l m) ≠ 0 := by
    intro he
    have := measure_univ (μ := uniform (volume : Measure Pt) (Q l m))
    rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, he, mul_zero] at this
    exact zero_ne_one this
  have hcent : center K = z + e ((1 - 2 * l) / 3, (1 - 2 * m) / 3) := by
    have hid_u : Integrable (fun x : Pt => x) (uniform (volume : Measure Pt) (Q l m)) := by
      rw [uniform]
      exact (continuous_id.continuousOn.integrableOn_compact (μ := (volume : Measure Pt))
        (Q_compact hl0 hl1 hm0 hm1)).smul_measure (ENNReal.inv_ne_top.mpr hQ_ne)
    have he_int : Integrable (fun x : Pt => e x) (uniform (volume : Measure Pt) (Q l m)) :=
      e.toContinuousLinearMap.integrable_comp hid_u
    rw [center, ← hlaw, integral_map (by fun_prop : Continuous fun x : Pt => z + e x).measurable.aemeasurable
      (show Continuous (fun x : V 2 => x) by fun_prop).aestronglyMeasurable,
      integral_add (integrable_const _) he_int, integral_const, probReal_univ, one_smul]
    congr 1
    exact (e.toContinuousLinearMap.integral_comp_comm hid_u).trans (congrArg e (Q_center hl0 hl1 hm0 hm1))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hH : ∀ x : Fin n → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (n : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i) := by
    intro x hx hs
    have hy : (fun i => z + e (x i)) ∈ fixedSum n K (n • center K) := by
      refine ⟨fun i => ⟨x i, hx i, rfl⟩, ?_⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← map_sum, hs, map_smul, hcent, nsmul_add]
      congr 1; exact Nat.cast_smul_eq_nsmul ℝ n _
    have hle := hmin hy
    change val ≤ ∑ i, f (z + e (x i)) at hle
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul : (n : ℝ) * (val / (n : ℝ)) = val := mul_div_cancel₀ val hn_pos.ne'
    linarith
  have hpos := hdual hh hH
  have hvol_pos : (0 : ℝ) < (volume : Measure Pt).real (Q l m) :=
    ENNReal.toReal_pos hQ_ne (Q_compact hl0 hl1 hm0 hm1).measure_lt_top.ne
  have hI : 0 ≤ ∫ y, (f y - val / (n : ℝ)) ∂uniformOn K := by
    rw [← hlaw, integral_map (by fun_prop : Continuous fun x : Pt => z + e x).measurable.aemeasurable
      (show Continuous (fun y : V 2 => f y - val / (n : ℝ)) by fun_prop).aestronglyMeasurable]
    change 0 ≤ ∫ x, h x ∂uniform (volume : Measure Pt) (Q l m)
    rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hvol_pos.le) hpos
  have := uniformOn_probability hk
  rw [integral_sub (int_on_body hk hf) (integrable_const _), integral_const,
    probReal_univ, one_smul] at hI
  have hmul : (n : ℝ) * (val / (n : ℝ)) = val := mul_div_cancel₀ val hn_pos.ne'
  nlinarith only [hI, hmul, hn_pos]

/-- Every normalized convex quadrilateral `Q l m` (and any invertible affine image)
is `4`-completely mixable. -/
theorem quad_exact_four {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (e : Pt ≃L[ℝ] V 2) (z : V 2) :
    Exact 4 ((fun p => z + e p) '' Q l m) := by
  refine quad_exact_of_dual (by decide) hl0 hl1 hm0 hm1 ?_ e z
  refine quad_dual_symm (fun {l' m'} hl0' hlm' hm2' {h} hh hH => ?_) hl0 hl1 hm0 hm1
  by_cases hl4 : l' ≤ 1 / 4
  · exact quad_dual_large_four hl0' hl4 (by linarith) hm2' hh hH
  · exact quad_dual_small_four (by linarith) hlm' hm2' hh hH

/-- Every normalized convex quadrilateral `Q l m` (and any invertible affine image)
is `5`-completely mixable. -/
theorem quad_exact_five {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (e : Pt ≃L[ℝ] V 2) (z : V 2) :
    Exact 5 ((fun p => z + e p) '' Q l m) := by
  refine quad_exact_of_dual (by decide) hl0 hl1 hm0 hm1 ?_ e z
  refine quad_dual_symm (fun {l' m'} hl0' hlm' hm2' {h} hh hH => ?_) hl0 hl1 hm0 hm1
  by_cases hl5 : l' ≤ 2 / 5
  · exact quad_dual_large_five hl0' hl5 (by linarith) hm2' hh hH
  · exact quad_dual_small_five (by linarith) hlm' hm2' hh hH

/-- Every normalized convex quadrilateral `Q l m` (and any invertible affine image)
satisfies `Exact n` for **every** `n ≥ 3`. -/
theorem quad_exact_all {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (e : Pt ≃L[ℝ] V 2) (z : V 2) {n : ℕ} (hn : 3 ≤ n) :
    Exact n ((fun p => z + e p) '' Q l m) :=
  exact_of_345 (quad_exact hl0 hl1 hm0 hm1 e z)
    (quad_exact_four hl0 hl1 hm0 hm1 e z)
    (quad_exact_five hl0 hl1 hm0 hm1 e z) hn

/-- **Complete Solution of Wang Problem 5 for All Convex Quadrilaterals**:
For every convex quadrilateral `K = convexHull ℝ {A, B, C, D} ⊂ ℝ²` (four vertices
in cyclic order whose diagonals are linearly independent and intersect in their
open interiors) and **every** `n ≥ 3`, `CompletelyMixable n (uniformOn K)` holds. -/
theorem convex_quadrilateral_all (A B C D : V 2)
    (hdiag : LinearIndependent ℝ ![C - A, D - B])
    (hcross : (openSegment ℝ A C ∩ openSegment ℝ B D).Nonempty)
    {n : ℕ} (hn : 3 ≤ n) :
    CompletelyMixable n (uniformOn (convexHull ℝ ({A, B, C, D} : Set (V 2)))) := by
  obtain ⟨O, ⟨a₁, b₁, ha₁, hb₁, hab₁, hO1⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hO2⟩⟩ := hcross
  let l := b₁; let m := b₂
  have hl0 : 0 < l := hb₁
  have hl1 : l < 1 := by linarith
  have hm0 : 0 < m := hb₂
  have hm1 : m < 1 := by linarith
  let b : Module.Basis (Fin 2) ℝ (V 2) :=
    basisOfLinearIndependentOfCardEqFinrank hdiag (by simp)
  let eLin : Pt ≃ₗ[ℝ] V 2 :=
    { toFun := fun p => p.1 • (C - A) + p.2 • (D - B)
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun r p => by simp [smul_add, smul_smul]
      invFun := fun v => (b.repr v 0, b.repr v 1)
      left_inv := fun ⟨p1, p2⟩ => by
        have h0 : b 0 = C - A := by simp [b]
        have h1 : b 1 = D - B := by simp [b]
        have hrepr : b.repr (p1 • (C - A) + p2 • (D - B)) =
            p1 • b.repr (b 0) + p2 • b.repr (b 1) := by
          rw [← h0, ← h1, map_add, map_smul, map_smul]
        dsimp only; rw [hrepr]; ext <;> simp [b.repr_self]
      right_inv := fun v => by
        have h0 : b 0 = C - A := by simp [b]
        have h1 : b 1 = D - B := by simp [b]
        have hs := b.sum_repr v
        rw [Fin.sum_univ_two, h0, h1] at hs; exact hs }
  let e : Pt ≃L[ℝ] V 2 := eLin.toContinuousLinearEquiv
  have he_app (x y : ℝ) : e (x, y) = x • (C - A) + y • (D - B) := rfl
  have hA : O + e (-l, 0) = A := by
    have : O = (1 - l) • A + l • C := by rw [← hO1, show a₁ = 1 - l by linarith]
    rw [he_app, this]; module
  have hC : O + e (1 - l, 0) = C := by
    have : O = (1 - l) • A + l • C := by rw [← hO1, show a₁ = 1 - l by linarith]
    rw [he_app, this]; module
  have hB : O + e (0, -m) = B := by
    have : O = (1 - m) • B + m • D := by rw [← hO2, show a₂ = 1 - m by linarith]
    rw [he_app, this]; module
  have hD : O + e (0, 1 - m) = D := by
    have : O = (1 - m) • B + m • D := by rw [← hO2, show a₂ = 1 - m by linarith]
    rw [he_app, this]; module
  let aff : Pt →ᵃ[ℝ] V 2 :=
    { toFun := fun p => O + e p
      linear := e.toLinearMap
      map_vadd' := fun p v => by simp [vadd_eq_add, map_add]; abel }
  have hKeq : (fun p => O + e p) '' Q l m = convexHull ℝ ({A, B, C, D} : Set (V 2)) := by
    rw [Q_eq_convexHull hl0 hl1 hm0 hm1, show (fun p => O + e p) = aff from rfl,
      aff.image_convexHull]
    congr 1; ext x
    simp only [mem_image, mem_insert_iff, mem_singleton_iff, aff, AffineMap.coe_mk]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
      · left; exact hA
      · right; left; exact hB
      · right; right; left; exact hC
      · right; right; right; exact hD
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨(-l, 0), by simp, hA⟩
      · exact ⟨(0, -m), by simp, hB⟩
      · exact ⟨(1 - l, 0), by simp, hC⟩
      · exact ⟨(0, 1 - m), by simp, hD⟩
  have hk : IsConvexBody ((fun p => O + e p) '' Q l m) := by
    have := body_translate ((Q_body hl0 hl1 hm0 hm1).image e) O
    rwa [image_image] at this
  rw [← hKeq]
  exact (exact_iff _ hk n).mp (quad_exact_all hl0 hl1 hm0 hm1 e O hn)

end Wang.Quad
