import Obstruction

/-!
Every convex quadrilateral in `ℝ²` has a `3`-completely mixable uniform law
(following Grunspan's 6-tableau duality proof, zero computer certificates).

Normalized form: `Q l m = conv {(-l, 0), (0, -m), (1-l, 0), (0, 1-m)}` for
`0 < l ≤ 1/2`, `0 < m ≤ 1/2`, with area `1/2` and centroid `g = ((1-2l)/3, (1-2m)/3)`.
Using `Wang.scalar_exact`, we prove that any continuous `h` with
`h x₁ + h x₂ + h x₃ ≥ 0` on centered triples satisfies `∫_{Q l m} h ≥ 0`,
and then transport to arbitrary Euclidean convex quadrilaterals via affine maps.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Quad

private lemma body_translate {d : ℕ} {K : Set (V d)} (hk : IsConvexBody K) (z : V d) :
    IsConvexBody ((fun x => z + x) '' K) := by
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

abbrev Pt := ℝ × ℝ

def det2 (p q r : Pt) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def triMap (p q r : Pt) (s : Pt) : Pt :=
  (1 - s.1 - s.2) • p + s.1 • q + s.2 • r

def stdTri : Set Pt := {s | 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ s.1 + s.2 ≤ 1}

def tri (p q r : Pt) : Set Pt := triMap p q r '' stdTri

def triAvg (h : Pt → ℝ) (p q r : Pt) : ℝ :=
  2 * ∫ s in stdTri, h (triMap p q r s)

def triInt (h : Pt → ℝ) (p q r : Pt) : ℝ :=
  |det2 p q r| * ∫ s in stdTri, h (triMap p q r s)

private instance pt_haar : (volume : Measure Pt).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

@[continuity, fun_prop]
lemma continuous_det2_right (p q : Pt) : Continuous (det2 p q) := by
  unfold det2; fun_prop

@[continuity, fun_prop]
lemma continuous_triMap (p q r : Pt) : Continuous (triMap p q r) := by
  unfold triMap; fun_prop

lemma stdTri_compact : IsCompact stdTri := by
  have hs : stdTri ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩; exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩
  have hcl : IsClosed stdTri :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hs

lemma tri_compact (p q r : Pt) : IsCompact (tri p q r) :=
  stdTri_compact.image (continuous_triMap p q r)

lemma stdTri_convex : Convex ℝ stdTri := by
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 s t hs ht hst
  simp only [stdTri, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma stdTri_body : Body stdTri := by
  refine ⟨stdTri_compact, stdTri_convex, ⟨(1 / 4, 1 / 4), ?_⟩⟩
  let U : Set Pt := {s | 0 < s.1 ∧ 0 < s.2 ∧ s.1 + s.2 < 1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hUsub : U ⊆ stdTri := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  exact interior_maximal hUsub hUo (by simp [U]; norm_num)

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

def ptEquiv : Pt ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  map_add' p q := by funext i; fin_cases i <;> simp
  map_smul' r p := by funext i; fin_cases i <;> simp
  left_inv p := by ext <;> simp
  right_inv v := by funext i; fin_cases i <;> simp

def ptBasis : Module.Basis (Fin 2) ℝ Pt := Module.Basis.ofEquivFun ptEquiv

lemma stdTri_vol : (volume : Measure Pt).real stdTri = (2 : ℝ)⁻¹ := by
  have hrow (a : ℝ) : volume {b : ℝ | (a, b) ∈ stdTri} =
      if a ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - a) else 0 := by
    by_cases ha : a ∈ Icc (0 : ℝ) 1
    · simp only [ha, ↓reduceIte]
      have heq : {b : ℝ | (a, b) ∈ stdTri} = Icc (0 : ℝ) (1 - a) := by
        ext b; simp only [stdTri, mem_ofPred_eq, mem_Icc]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨ha.1, h.1, by linarith [h.2]⟩⟩
      rw [heq, Real.volume_Icc, sub_zero]
    · simp only [ha, ↓reduceIte]
      have hempty : {b : ℝ | (a, b) ∈ stdTri} = ∅ := by
        ext b; simp only [stdTri, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2 h3; exact ha ⟨h1, by linarith⟩
      rw [hempty, measure_empty]
  have hμ : (volume : Measure Pt) stdTri = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) stdTri = _
    rw [Measure.prod_apply stdTri_compact.measurableSet]
    simp_rw [show ∀ a : ℝ, Prod.mk a ⁻¹' stdTri = {b : ℝ | (a, b) ∈ stdTri} from fun _ => rfl, hrow]
    have heq : (∫⁻ a : ℝ, if a ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - a) else 0) =
        ∫⁻ a in Icc (0 : ℝ) 1, ENNReal.ofReal (1 - a) := by
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1; ext a; simp [Set.indicator]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal
      ((show Continuous (fun a : ℝ => 1 - a) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun a ha => sub_nonneg.mpr ha.2)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  rw [Measure.real, hμ, ENNReal.toReal_ofReal (by norm_num)]

/-- Affine map `triMap p q r` sends `stdTri` onto `tri p q r` with Jacobian `|det2 p q r|`. -/
lemma triInt_eq_setIntegral {h : Pt → ℝ} (hh : Continuous h) {p q r : Pt}
    (hd : det2 p q r ≠ 0) :
    triInt h p q r = ∫ x in tri p q r, h x := by
  let d := det2 p q r
  let eLin : Pt ≃ₗ[ℝ] Pt :=
    { toFun := fun s => (s.1 * (q.1 - p.1) + s.2 * (r.1 - p.1),
                         s.1 * (q.2 - p.2) + s.2 * (r.2 - p.2))
      map_add' := fun s t => by ext <;> simp <;> ring
      map_smul' := fun a s => by ext <;> simp <;> ring
      invFun := fun u => (((r.2 - p.2) * u.1 - (r.1 - p.1) * u.2) / d,
                          (-(q.2 - p.2) * u.1 + (q.1 - p.1) * u.2) / d)
      left_inv := fun ⟨s1, s2⟩ => by
        have hd' : d ≠ 0 := hd
        ext <;> dsimp only <;> field_simp [hd'] <;> dsimp only [d, det2] <;> ring
      right_inv := fun ⟨u1, u2⟩ => by
        have hd' : d ≠ 0 := hd
        ext <;> dsimp only <;> field_simp [hd'] <;> dsimp only [d, det2] <;> ring }
  let e : Pt ≃L[ℝ] Pt := eLin.toContinuousLinearEquiv
  have hA_eq : (fun s : Pt => p + e s) = triMap p q r := by
    funext s; ext <;> simp [e, eLin, triMap] <;> ring
  have hdet : LinearMap.det e.toLinearMap = det2 p q r := by
    rw [← LinearMap.det_toMatrix ptBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, ptBasis, ptEquiv, e, eLin, det2]
    ring
  have hvol_e : (volume : Measure Pt).real (e '' stdTri) = |det2 p q r| * (2 : ℝ)⁻¹ := by
    rw [Measure.real, show (e : Pt → Pt) = e.toLinearMap from rfl,
      Measure.addHaar_image_linearMap (volume : Measure Pt) e.toLinearMap stdTri,
      hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real, stdTri_vol]
  have hvol_pos : 0 < (volume : Measure Pt).real (e '' stdTri) := by
    rw [hvol_e]; exact mul_pos (abs_pos.mpr hd) (by norm_num)
  have hlaw : (uniform (volume : Measure Pt) stdTri).map e =
      uniform (volume : Measure Pt) (e '' stdTri) :=
    uniform_image stdTri_body (volume : Measure Pt) (volume : Measure Pt) e
  have htrans : ∫ x in (fun s => p + e s) '' stdTri, h x =
      ∫ y in e '' stdTri, h (p + y) := by
    have : (fun s => p + e s) '' stdTri = (fun y => p + y) '' (e '' stdTri) := by
      ext x; simp [image_image]
    rw [this]
    exact (measurePreserving_add_left (volume : Measure Pt) p).setIntegral_image_emb
      (Homeomorph.addLeft p).measurableEmbedding h (e '' stdTri)
  have he_int : ∫ y, h (p + y) ∂uniform (volume : Measure Pt) (e '' stdTri) =
      ∫ s, h (p + e s) ∂uniform (volume : Measure Pt) stdTri := by
    rw [← hlaw, integral_map e.continuous.measurable.aemeasurable
      (show Continuous (fun y : Pt => h (p + y)) by fun_prop).aestronglyMeasurable]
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

lemma triAvg_swap {h : Pt → ℝ} (P Q R : Pt) : triAvg h P Q R = triAvg h P R Q := by
  unfold triAvg; congr 1
  have hpre : Prod.swap ⁻¹' stdTri = stdTri := by
    ext ⟨a, b⟩; simp [stdTri, add_comm, and_left_comm]
  have heq := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding (fun s : Pt => h (triMap P Q R s)) stdTri
  rw [hpre] at heq
  change ∫ s in stdTri, h (triMap P Q R s) ∂(volume.prod volume) = _
  rw [← heq]
  refine setIntegral_congr_fun stdTri_compact.measurableSet fun s _ => ?_
  congr 1; simp [triMap]; abel

lemma triAvg_cyc {h : Pt → ℝ} (hh : Continuous h) (P Q R : Pt) :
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
    conv_lhs => rw [← hlaw]
    rw [integral_map (by fun_prop : Continuous f).measurable.aemeasurable
      (show Continuous (fun s : Pt => h (triMap Q R P s)) by fun_prop).aestronglyMeasurable]
  have hpt : (fun s : Pt => h (triMap Q R P (f s))) = (fun s : Pt => h (triMap P Q R s)) := by
    funext s; congr 1; ext <;> simp [triMap, f, e0, e0Lin] <;> ring
  rw [hpt] at hint
  rw [uniform, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_inv, ← Measure.real, stdTri_vol, smul_eq_mul, smul_eq_mul, inv_inv] at hint
  unfold triAvg; exact hint.symm

lemma triInt_eq_half_area_mul {h : Pt → ℝ} (p q r : Pt) :
    triInt h p q r = (|det2 p q r| / 2) * triAvg h p q r := by
  unfold triInt triAvg; ring

lemma triAvg_tableau {K : Set Pt} {g : Pt} {h : Pt → ℝ}
    (hK : Convex ℝ K) (hh : Continuous h)
    (hH : ∀ x : Fin 3 → Pt, (∀ i, x i ∈ K) → (∑ i, x i) = (3 : ℝ) • g → 0 ≤ ∑ i, h (x i))
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : Pt}
    (hm1 : X₁ ∈ K ∧ Y₁ ∈ K ∧ Z₁ ∈ K)
    (hm2 : X₂ ∈ K ∧ Y₂ ∈ K ∧ Z₂ ∈ K)
    (hm3 : X₃ ∈ K ∧ Y₃ ∈ K ∧ Z₃ ∈ K)
    (hcX : X₁ + X₂ + X₃ = (3 : ℝ) • g)
    (hcY : Y₁ + Y₂ + Y₃ = (3 : ℝ) • g)
    (hcZ : Z₁ + Z₂ + Z₃ = (3 : ℝ) • g) :
    0 ≤ triAvg h X₁ Y₁ Z₁ + triAvg h X₂ Y₂ Z₂ + triAvg h X₃ Y₃ Z₃ := by
  have hmem (X Y Z : Pt) (hX : X ∈ K) (hY : Y ∈ K) (hZ : Z ∈ K) {s : Pt} (hs : s ∈ stdTri) :
      triMap X Y Z s ∈ K := by
    let w : Fin 3 → ℝ := ![1 - s.1 - s.2, s.1, s.2]
    let v : Fin 3 → Pt := ![X, Y, Z]
    have hw (i : Fin 3) : 0 ≤ w i := by
      fin_cases i <;> simp [w] <;> linarith [hs.1, hs.2.1, hs.2.2]
    have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    have hv (i : Fin 3) : v i ∈ K := by fin_cases i <;> assumption
    have heq : ∑ i, w i • v i = triMap X Y Z s := by
      simp [w, v, triMap, Fin.sum_univ_three]
    rw [← heq]
    exact hK.sum_mem (fun i _ => hw i) hw1 (fun i _ => hv i)
  have hi (X Y Z : Pt) : IntegrableOn (fun s => h (triMap X Y Z s)) stdTri :=
    (hh.comp (continuous_triMap X Y Z)).continuousOn.integrableOn_compact stdTri_compact
  have hpt (s : Pt) (hs : s ∈ stdTri) :
      0 ≤ (h (triMap X₁ Y₁ Z₁ s) + h (triMap X₂ Y₂ Z₂ s)) + h (triMap X₃ Y₃ Z₃ s) := by
    let x : Fin 3 → Pt := ![triMap X₁ Y₁ Z₁ s, triMap X₂ Y₂ Z₂ s, triMap X₃ Y₃ Z₃ s]
    have hx : ∀ i, x i ∈ K := by
      intro i; fin_cases i
      · exact hmem _ _ _ hm1.1 hm1.2.1 hm1.2.2 hs
      · exact hmem _ _ _ hm2.1 hm2.2.1 hm2.2.2 hs
      · exact hmem _ _ _ hm3.1 hm3.2.1 hm3.2.2 hs
    have hsum : ∑ i, x i = (3 : ℝ) • g := by
      have hx0 : x 0 = triMap X₁ Y₁ Z₁ s := rfl
      have hx1 : x 1 = triMap X₂ Y₂ Z₂ s := rfl
      have hx2 : x 2 = triMap X₃ Y₃ Z₃ s := rfl
      rw [Fin.sum_univ_three, hx0, hx1, hx2]
      have hX1 := congrArg Prod.fst hcX; have hX2 := congrArg Prod.snd hcX
      have hY1 := congrArg Prod.fst hcY; have hY2 := congrArg Prod.snd hcY
      have hZ1 := congrArg Prod.fst hcZ; have hZ2 := congrArg Prod.snd hcZ
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hX1 hX2 hY1 hY2 hZ1 hZ2
      ext <;> simp only [triMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination (1 - s.1 - s.2) * hX1 + s.1 * hY1 + s.2 * hZ1
      · linear_combination (1 - s.1 - s.2) * hX2 + s.1 * hY2 + s.2 * hZ2
    have hres := hH x hx hsum
    have hx0 : x 0 = triMap X₁ Y₁ Z₁ s := rfl
    have hx1 : x 1 = triMap X₂ Y₂ Z₂ s := rfl
    have hx2 : x 2 = triMap X₃ Y₃ Z₃ s := rfl
    rw [Fin.sum_univ_three, hx0, hx1, hx2] at hres
    exact hres
  have hint := setIntegral_nonneg (μ := (volume : Measure Pt)) stdTri_compact.measurableSet hpt
  have hsplit1 : ∫ s in stdTri, ((h (triMap X₁ Y₁ Z₁ s) + h (triMap X₂ Y₂ Z₂ s)) + h (triMap X₃ Y₃ Z₃ s)) =
      (∫ s in stdTri, (h (triMap X₁ Y₁ Z₁ s) + h (triMap X₂ Y₂ Z₂ s))) +
      ∫ s in stdTri, h (triMap X₃ Y₃ Z₃ s) :=
    integral_add ((hi X₁ Y₁ Z₁).add (hi X₂ Y₂ Z₂)) (hi X₃ Y₃ Z₃)
  have hsplit2 : ∫ s in stdTri, (h (triMap X₁ Y₁ Z₁ s) + h (triMap X₂ Y₂ Z₂ s)) =
      (∫ s in stdTri, h (triMap X₁ Y₁ Z₁ s)) + ∫ s in stdTri, h (triMap X₂ Y₂ Z₂ s) :=
    integral_add (hi X₁ Y₁ Z₁) (hi X₂ Y₂ Z₂)
  rw [hsplit1, hsplit2] at hint
  unfold triAvg; linarith

lemma triAvg_affine (a : Pt) (g p q r : Pt) :
    triAvg (fun x => a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2)) p q r =
      a.1 * ((p.1 + q.1 + r.1) / 3 - g.1) + a.2 * ((p.2 + q.2 + r.2) / 3 - g.2) := by
  have hi (f : Pt → ℝ) (hf : Continuous f) : IntegrableOn f stdTri :=
    hf.continuousOn.integrableOn_compact stdTri_compact
  have h1 : ∫ s in stdTri, s.1 = (6 : ℝ)⁻¹ := by
    have hrow (x : ℝ) : ∫ y in {y : ℝ | (x, y) ∈ stdTri}, x =
        if x ∈ Icc (0 : ℝ) 1 then x * (1 - x) else 0 := by
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · simp only [hx, ↓reduceIte]
        have heq : {y : ℝ | (x, y) ∈ stdTri} = Icc (0 : ℝ) (1 - x) := by
          ext y; simp only [stdTri, mem_ofPred_eq, mem_Icc]
          exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
        rw [heq, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          sub_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2), mul_comm]
      · simp only [hx, ↓reduceIte]
        have heq : {y : ℝ | (x, y) ∈ stdTri} = ∅ := by
          ext y; simp only [stdTri, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2 h3; exact hx ⟨h1, by linarith⟩
        rw [heq, setIntegral_empty]
    have hprod : ∫ s in stdTri, s.1 =
        ∫ s : Pt, stdTri.indicator (fun s : Pt => s.1) s ∂(volume.prod volume) :=
      (integral_indicator stdTri_compact.measurableSet).symm
    rw [hprod, integral_prod _ ((hi Prod.fst continuous_fst).integrable_indicator stdTri_compact.measurableSet)]
    have hcongr (x : ℝ) : (∫ y : ℝ, stdTri.indicator (fun s : Pt => s.1) (x, y)) =
        if x ∈ Icc (0 : ℝ) 1 then x * (1 - x) else 0 := by
      rw [← hrow x]
      have : (fun y : ℝ => stdTri.indicator (fun s : Pt => s.1) (x, y)) =
          {y : ℝ | (x, y) ∈ stdTri}.indicator (fun _ => x) := by
        ext y; simp [Set.indicator]
      rw [this, integral_indicator]
      exact stdTri_compact.measurableSet.preimage (measurable_const.prodMk measurable_id)
    simp_rw [hcongr]
    have : (fun x : ℝ => if x ∈ Icc (0 : ℝ) 1 then x * (1 - x) else 0) =
        (Icc (0 : ℝ) 1).indicator (fun x : ℝ => x - x ^ 2) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> (simp [Set.indicator, hx]; try ring)
    rw [this, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _),
      integral_id, integral_pow]
    norm_num
  have h2 : ∫ s in stdTri, s.2 = (6 : ℝ)⁻¹ := by
    have hswap : Prod.swap ⁻¹' stdTri = stdTri := by
      ext ⟨a, b⟩; simp [stdTri, add_comm, and_left_comm]
    have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding (fun s : Pt => s.1) stdTri
    rw [hswap] at this
    simp only [Prod.fst_swap] at this
    change ∫ s in stdTri, s.2 ∂(volume.prod volume) = _
    rw [this]; exact h1
  have h0 : ∫ _ in stdTri, (1 : ℝ) = (2 : ℝ)⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, mul_one, stdTri_vol]
  have hcoord (u v w : ℝ) :
      ∫ s in stdTri, ((1 - s.1 - s.2) * u + s.1 * v + s.2 * w) = (u + v + w) / 6 := by
    have : (fun s : Pt => (1 - s.1 - s.2) * u + s.1 * v + s.2 * w) =
        (fun s : Pt => u + (v - u) * s.1 + (w - u) * s.2) := funext fun s => by ring
    rw [this, integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      setIntegral_const, smul_eq_mul, stdTri_vol,
      integral_const_mul, integral_const_mul, h1, h2]
    ring
  unfold triAvg
  have heq : (fun s : Pt => a.1 * ((triMap p q r s).1 - g.1) + a.2 * ((triMap p q r s).2 - g.2)) =
      (fun s : Pt => a.1 * ((1 - s.1 - s.2) * p.1 + s.1 * q.1 + s.2 * r.1) +
        a.2 * ((1 - s.1 - s.2) * p.2 + s.1 * q.2 + s.2 * r.2) - (a.1 * g.1 + a.2 * g.2)) :=
    funext fun s => by simp [triMap]; ring
  rw [heq, integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_const_mul, integral_const_mul, hcoord, hcoord,
    setIntegral_const, smul_eq_mul, stdTri_vol]
  ring

lemma triAvg_sub_linear (h : Pt → ℝ) (hh : Continuous h) (a g p q r : Pt) :
    triAvg (fun x => h x - (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2))) p q r =
      triAvg h p q r - (a.1 * ((p.1 + q.1 + r.1) / 3 - g.1) + a.2 * ((p.2 + q.2 + r.2) / 3 - g.2)) := by
  have hi1 : IntegrableOn (fun s => h (triMap p q r s)) stdTri :=
    (hh.comp (continuous_triMap p q r)).continuousOn.integrableOn_compact stdTri_compact
  have hi2 : IntegrableOn (fun s => a.1 * ((triMap p q r s).1 - g.1) + a.2 * ((triMap p q r s).2 - g.2)) stdTri :=
    (show Continuous fun s : Pt => a.1 * ((triMap p q r s).1 - g.1) + a.2 * ((triMap p q r s).2 - g.2) by
      fun_prop).continuousOn.integrableOn_compact stdTri_compact
  have hsub : ∫ s in stdTri, (h (triMap p q r s) - (a.1 * ((triMap p q r s).1 - g.1) + a.2 * ((triMap p q r s).2 - g.2))) =
      (∫ s in stdTri, h (triMap p q r s)) -
      ∫ s in stdTri, (a.1 * ((triMap p q r s).1 - g.1) + a.2 * ((triMap p q r s).2 - g.2)) :=
    integral_sub hi1 hi2
  rw [← triAvg_affine a g p q r]
  unfold triAvg
  rw [hsub, mul_sub]

lemma tri_mem_iff_det {p q r x : Pt} (hpos : 0 < det2 p q r) :
    x ∈ tri p q r ↔ 0 ≤ det2 p q x ∧ 0 ≤ det2 q r x ∧ 0 ≤ det2 r p x := by
  have hs_eq (s : Pt) (hx : triMap p q r s = x) :
      det2 p q x = s.2 * det2 p q r ∧
      det2 q r x = (1 - s.1 - s.2) * det2 p q r ∧
      det2 r p x = s.1 * det2 p q r := by
    obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
    refine ⟨by unfold det2; rw [← hx1, ← hx2]; ring,
            by unfold det2; rw [← hx1, ← hx2]; ring,
            by unfold det2; rw [← hx1, ← hx2]; ring⟩
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨h1, h2, h3⟩ := hs_eq s hx
    rw [h1, h2, h3]
    exact ⟨mul_nonneg hs.2.1 hpos.le, mul_nonneg (by linarith [hs.2.2]) hpos.le,
      mul_nonneg hs.1 hpos.le⟩
  · rintro ⟨h1, h2, h3⟩
    let s : Pt := (det2 r p x / det2 p q r, det2 p q x / det2 p q r)
    refine ⟨s, ⟨div_nonneg h3 hpos.le, div_nonneg h1 hpos.le, ?_⟩, ?_⟩
    · rw [← add_div, div_le_one hpos]
      have hsum : det2 p q x + det2 q r x + det2 r p x = det2 p q r := by unfold det2; ring
      linarith
    · have hsum : det2 p q x + det2 q r x + det2 r p x = det2 p q r := by unfold det2; ring
      ext <;> simp only [triMap, s, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [hpos.ne'] <;> unfold det2 <;> ring

lemma tri_convex (p q r : Pt) : Convex ℝ (tri p q r) := by
  let A : Pt →ᵃ[ℝ] Pt :=
    { toFun := triMap p q r
      linear :=
        { toFun := fun s => s.1 • (q - p) + s.2 • (r - p)
          map_add' := fun s t => by simp [add_smul]; abel
          map_smul' := fun a s => by simp [smul_add, smul_smul] }
      map_vadd' := fun s v => by
        simp [triMap, vadd_eq_add, add_smul, sub_smul, smul_sub]; abel }
  exact stdTri_convex.affine_image A

lemma tri_vertex_mem (p q r : Pt) : p ∈ tri p q r ∧ q ∈ tri p q r ∧ r ∈ tri p q r := by
  refine ⟨⟨(0, 0), by simp [stdTri], by simp [triMap]⟩,
    ⟨(1, 0), by simp [stdTri], by simp [triMap]⟩,
    ⟨(0, 1), by simp [stdTri], by simp [triMap]⟩⟩

lemma tri_subset_quad {K : Set Pt} (hK : Convex ℝ K) {p q r : Pt}
    (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K) : tri p q r ⊆ K := by
  rintro _ ⟨s, hs, rfl⟩
  let w : Fin 3 → ℝ := ![1 - s.1 - s.2, s.1, s.2]
  let v : Fin 3 → Pt := ![p, q, r]
  have hw (i : Fin 3) : 0 ≤ w i := by fin_cases i <;> simp [w] <;> linarith [hs.1, hs.2.1, hs.2.2]
  have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
  have hv (i : Fin 3) : v i ∈ K := by fin_cases i <;> assumption
  have heq : ∑ i, w i • v i = triMap p q r s := by simp [w, v, triMap, Fin.sum_univ_three]
  rw [← heq]; exact hK.sum_mem (fun i _ => hw i) hw1 (fun i _ => hv i)

lemma line_null (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (volume : Measure Pt) {p : Pt | a * p.1 + b * p.2 = c} = 0 := by
  rcases hab with ha | hb
  · change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = 0
    rw [Measure.prod_apply_symm (isClosed_eq (by fun_prop) continuous_const).measurableSet]
    have h0 (y : ℝ) : volume {x : ℝ | a * x + b * y = c} = 0 := by
      have : {x : ℝ | a * x + b * y = c} = {(c - b * y) / a} := by
        ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
        field_simp [ha]; constructor <;> intro h <;> linarith
      rw [this, Real.volume_singleton]
    simp_rw [show ∀ y : ℝ, (fun x => (x, y)) ⁻¹' {p : Pt | a * p.1 + b * p.2 = c} =
      {x : ℝ | a * x + b * y = c} from fun _ => rfl, h0]
    simp
  · change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = 0
    rw [Measure.prod_apply (isClosed_eq (by fun_prop) continuous_const).measurableSet]
    have h0 (x : ℝ) : volume {y : ℝ | a * x + b * y = c} = 0 := by
      have : {y : ℝ | a * x + b * y = c} = {(c - a * x) / b} := by
        ext y; simp only [mem_ofPred_eq, mem_singleton_iff]
        field_simp [hb]; constructor <;> intro h <;> linarith
      rw [this, Real.volume_singleton]
    simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : Pt | a * p.1 + b * p.2 = c} =
      {y : ℝ | a * x + b * y = c} from fun _ => rfl, h0]
    simp

lemma det_line_null {p q : Pt} (hne : p ≠ q) :
    volume {x : Pt | det2 p q x = 0} = 0 := by
  have heq : {x : Pt | det2 p q x = 0} =
      {x : Pt | (p.2 - q.2) * x.1 + (q.1 - p.1) * x.2 = p.2 * q.1 - p.1 * q.2} := by
    ext x; simp only [det2, mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [heq]
  apply line_null
  by_contra! h
  exact hne (Prod.ext (by linarith [h.2]) (by linarith [h.1]))

lemma tri_ae_disjoint {p₁ q₁ r₁ p₂ q₂ r₂ u v : Pt} (huv : u ≠ v)
    (_h1 : 0 < det2 p₁ q₁ r₁) (_h2 : 0 < det2 p₂ q₂ r₂)
    (hsep : ∀ x, x ∈ tri p₁ q₁ r₁ → x ∈ tri p₂ q₂ r₂ → det2 u v x = 0) :
    AEDisjoint volume (tri p₁ q₁ r₁) (tri p₂ q₂ r₂) :=
  measure_mono_null (fun x hx => hsep x hx.1 hx.2) (det_line_null huv)

lemma tri_measurable (p q r : Pt) : MeasurableSet (tri p q r) :=
  (tri_compact p q r).measurableSet

/-- Normalized convex quadrilateral `Q l m` with vertices `(-l,0), (0,-m), (1-l,0), (0,1-m)`. -/
def Q (l m : ℝ) : Set Pt :=
  let L := 1 - l; let M := 1 - m
  {p | 0 ≤ det2 (-l, 0) (0, -m) p ∧ 0 ≤ det2 (0, -m) (L, 0) p ∧
       0 ≤ det2 (L, 0) (0, M) p ∧ 0 ≤ det2 (0, M) (-l, 0) p}

lemma Q_compact {l m : ℝ} (_hl0 : 0 < l) (_hl1 : l < 1) (_hm0 : 0 < m) (_hm1 : m < 1) :
    IsCompact (Q l m) := by
  have hcl : IsClosed (Q l m) :=
    (isClosed_le continuous_const (continuous_det2_right _ _)).inter
      ((isClosed_le continuous_const (continuous_det2_right _ _)).inter
        ((isClosed_le continuous_const (continuous_det2_right _ _)).inter
          (isClosed_le continuous_const (continuous_det2_right _ _))))
  have hsub : Q l m ⊆ Icc (-l) (1 - l) ×ˢ Icc (-m) (1 - m) := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
    simp only [det2] at h1 h2 h3 h4
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

lemma Q_convex (l m : ℝ) : Convex ℝ (Q l m) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
  have hcomb (P R : Pt) (c1 : 0 ≤ det2 P R (x₁, y₁)) (c2 : 0 ≤ det2 P R (x₂, y₂)) :
      0 ≤ det2 P R (a * x₁ + b * x₂, a * y₁ + b * y₂) := by
    have heq : det2 P R (a * x₁ + b * x₂, a * y₁ + b * y₂) =
        a * det2 P R (x₁, y₁) + b * det2 P R (x₂, y₂) := by
      have hb' : b = 1 - a := by linarith
      subst hb'; unfold det2; ring
    rw [heq]; exact add_nonneg (mul_nonneg ha c1) (mul_nonneg hb c2)
  exact ⟨hcomb _ _ h₁.1 h₂.1, hcomb _ _ h₁.2.1 h₂.2.1,
         hcomb _ _ h₁.2.2.1 h₂.2.2.1, hcomb _ _ h₁.2.2.2 h₂.2.2.2⟩

lemma Q_eq_convexHull {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1) :
    Q l m = convexHull ℝ ({(-l, 0), (0, -m), (1 - l, 0), (0, 1 - m)} : Set Pt) := by
  let A : Pt := (-l, 0); let B : Pt := (0, -m); let C : Pt := (1 - l, 0); let D : Pt := (0, 1 - m)
  apply Subset.antisymm
  · rintro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
    simp only [det2] at h1 h2 h3 h4
    by_cases hy : y ≤ 0
    · have ht : (x, y) ∈ tri A B C :=
        (tri_mem_iff_det (by simp [A, B, C, det2]; linarith)).mpr
          ⟨by simp [A, B, det2]; linarith, by simp [B, C, det2]; linarith,
           by simp [C, A, det2]; linarith⟩
      exact tri_subset_quad (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp [A])) (subset_convexHull ℝ _ (by simp [B]))
        (subset_convexHull ℝ _ (by simp [C])) ht
    · have ht : (x, y) ∈ tri C D A :=
        (tri_mem_iff_det (by simp [C, D, A, det2]; linarith)).mpr
          ⟨by simp [C, D, det2]; linarith, by simp [D, A, det2]; linarith,
           by simp [A, C, det2]; linarith⟩
      exact tri_subset_quad (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp [C])) (subset_convexHull ℝ _ (by simp [D]))
        (subset_convexHull ℝ _ (by simp [A])) ht
  · refine convexHull_min ?_ (Q_convex l m)
    rintro p (rfl | rfl | rfl | rfl) <;>
      simp only [Q, mem_ofPred_eq, det2] <;>
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma quad_tri_int {h' : Pt → ℝ} (hh' : Continuous h') {P Q R : Pt}
    (hP : 0 < det2 P Q R) :
    ∫ x in tri P Q R, h' x = (det2 P Q R / 2) * triAvg h' P Q R := by
  rw [← triInt_eq_setIntegral hh' hP.ne', triInt_eq_half_area_mul, abs_of_pos hP]

private lemma quad_part2 {h' : Pt → ℝ} (hh' : Continuous h')
    {S : Set Pt} {P₁ Q₁ R₁ P₂ Q₂ R₂ u v : Pt} (huv : u ≠ v)
    (h1 : 0 < det2 P₁ Q₁ R₁) (h2 : 0 < det2 P₂ Q₂ R₂)
    (heq : S = tri P₁ Q₁ R₁ ∪ tri P₂ Q₂ R₂)
    (hsep : ∀ x, x ∈ tri P₁ Q₁ R₁ → x ∈ tri P₂ Q₂ R₂ → det2 u v x = 0) :
    ∫ x in S, h' x = (det2 P₁ Q₁ R₁ / 2) * triAvg h' P₁ Q₁ R₁ +
                      (det2 P₂ Q₂ R₂ / 2) * triAvg h' P₂ Q₂ R₂ := by
  rw [heq, setIntegral_union₀ (tri_ae_disjoint huv h1 h2 hsep)
    (tri_measurable _ _ _).nullMeasurableSet
    (hh'.continuousOn.integrableOn_compact (tri_compact _ _ _))
    (hh'.continuousOn.integrableOn_compact (tri_compact _ _ _)),
    quad_tri_int hh' h1, quad_tri_int hh' h2]

private lemma quad_AFD_split {l' m' : ℝ} (hl0' : 0 < l') (hl1' : l' < 1) (hm0' : 0 < m')
    {h' : Pt → ℝ} (hh' : Continuous h') :
    let L' := 1 - l'; let M' := 1 - m'; let β' := 1 - 2 * m'
    let A' : Pt := (-l', 0); let D' : Pt := (0, M'); let F' : Pt := (0, β')
    let U' : Pt := (-l' ^ 2, L' * M')
    l' * m' * triAvg h' A' F' D' =
      (l' * L') * m' * triAvg h' A' F' U' + l' ^ 2 * m' * triAvg h' D' F' U' := by
  intro L' M' β' A' D' F' U'
  have hL0' : 0 < L' := sub_pos.mpr hl1'
  have dAFD : det2 A' F' D' = l' * m' := by dsimp only [A', F', D', det2, β', M']; ring
  have dAFU : det2 A' F' U' = (l' * L') * m' := by dsimp only [A', F', U', det2, β', L', M']; ring
  have dDFU : det2 D' U' F' = l' ^ 2 * m' := by dsimp only [D', U', F', det2, β', L', M']; ring
  have hU_AD : U' ∈ tri A' F' D' := by
    have : U' = l' • A' + L' • D' := by ext <;> (simp [U', A', D', L']; try ring)
    rw [this]; exact tri_convex A' F' D' (tri_vertex_mem A' F' D').1
      (tri_vertex_mem A' F' D').2.2 hl0'.le hL0'.le (by dsimp only [L']; ring)
  have hsp := quad_part2 hh' (S := tri A' F' D') (u := F') (v := U')
    (by intro he; have := congrArg Prod.fst he; simp [F', U'] at this; nlinarith)
    (by rw [dAFU]; positivity) (by rw [dDFU]; positivity)
    (by
      ext x; constructor
      · intro hx
        obtain ⟨hAF, hFD, hDA⟩ := (tri_mem_iff_det (by rw [dAFD]; positivity)).mp hx
        by_cases hFU : 0 ≤ det2 F' U' x
        · left; exact (tri_mem_iff_det (by rw [dAFU]; positivity)).mpr
            ⟨hAF, hFU, by simp [U', A', D', det2, L', M'] at hDA ⊢; nlinarith⟩
        · right; exact (tri_mem_iff_det (by rw [dDFU]; positivity)).mpr
            ⟨by simp [D', U', A', det2, L', M'] at hDA ⊢; nlinarith,
             by unfold det2 at hFU ⊢; linarith, hFD⟩
      · rintro (hx | hx)
        · exact tri_subset_quad (tri_convex A' F' D') (tri_vertex_mem A' F' D').1
            (tri_vertex_mem A' F' D').2.1 hU_AD hx
        · exact tri_subset_quad (tri_convex A' F' D') (tri_vertex_mem A' F' D').2.2
            hU_AD (tri_vertex_mem A' F' D').2.1 hx)
    (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det (by rw [dAFU]; positivity)).mp hx1).2.1
      have a2 := ((tri_mem_iff_det (by rw [dDFU]; positivity)).mp hx2).2.1
      unfold det2 at a1 a2 ⊢; linarith)
  rw [quad_tri_int hh' (by rw [dAFD]; positivity), dAFD, dAFU, dDFU, triAvg_swap D' U' F'] at hsp
  linarith

private lemma quad_CFD_split {l' m' : ℝ} (hl0' : 0 < l') (hl1' : l' < 1) (hm0' : 0 < m')
    {h' : Pt → ℝ} (hh' : Continuous h') :
    let L' := 1 - l'; let M' := 1 - m'; let β' := 1 - 2 * m'
    let C' : Pt := (L', 0); let D' : Pt := (0, M'); let F' : Pt := (0, β')
    let V' : Pt := (L' ^ 2, l' * M')
    L' * m' * triAvg h' C' D' F' =
      (l' * L') * m' * triAvg h' C' F' V' + L' ^ 2 * m' * triAvg h' D' F' V' := by
  intro L' M' β' C' D' F' V'
  have hL0' : 0 < L' := sub_pos.mpr hl1'
  have dCFD : det2 C' D' F' = L' * m' := by dsimp only [C', D', F', det2, β', M']; ring
  have dCFV : det2 C' V' F' = (l' * L') * m' := by dsimp only [C', V', F', det2, β', L', M']; ring
  have dDFV : det2 D' F' V' = L' ^ 2 * m' := by dsimp only [D', F', V', det2, β', L', M']; ring
  have hV_CD : V' ∈ tri C' D' F' := by
    have : V' = L' • C' + l' • D' := by ext <;> (simp [V', C', D', L']; try ring)
    rw [this]; exact tri_convex C' D' F' (tri_vertex_mem C' D' F').1
      (tri_vertex_mem C' D' F').2.1 hL0'.le hl0'.le (by dsimp only [L']; ring)
  have hsp := quad_part2 hh' (S := tri C' D' F') (u := F') (v := V')
    (by intro he; have := congrArg Prod.fst he; simp [F', V'] at this; nlinarith)
    (by rw [dCFV]; positivity) (by rw [dDFV]; positivity)
    (by
      ext x; constructor
      · intro hx
        obtain ⟨hCD, hDF, hFC⟩ := (tri_mem_iff_det (by rw [dCFD]; positivity)).mp hx
        by_cases hVF : 0 ≤ det2 V' F' x
        · left; exact (tri_mem_iff_det (by rw [dCFV]; positivity)).mpr
            ⟨by simp [C', V', D', det2, L', M'] at hCD ⊢; nlinarith, hVF, hFC⟩
        · right; exact (tri_mem_iff_det (by rw [dDFV]; positivity)).mpr
            ⟨hDF, by unfold det2 at hVF ⊢; linarith,
             by simp [V', D', C', det2, L', M'] at hCD ⊢; nlinarith⟩
      · rintro (hx | hx)
        · exact tri_subset_quad (tri_convex C' D' F') (tri_vertex_mem C' D' F').1
            hV_CD (tri_vertex_mem C' D' F').2.2 hx
        · exact tri_subset_quad (tri_convex C' D' F') (tri_vertex_mem C' D' F').2.1
            (tri_vertex_mem C' D' F').2.2 hV_CD hx)
    (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det (by rw [dCFV]; positivity)).mp hx1).2.1
      have a2 := ((tri_mem_iff_det (by rw [dDFV]; positivity)).mp hx2).2.1
      unfold det2 at a1 a2 ⊢; linarith)
  rw [quad_tri_int hh' (by rw [dCFD]; positivity), dCFD, dCFV, dDFV, triAvg_swap C' V' F'] at hsp
  linarith

set_option maxHeartbeats 600000 in
private lemma quad_ACD_split {l' m' : ℝ} (hl0' : 0 < l') (hl1' : l' < 1) (hm0' : 0 < m') (hm2' : m' ≤ 1 / 2)
    {h' : Pt → ℝ} (hh' : Continuous h') :
    let L' := 1 - l'; let M' := 1 - m'; let β' := 1 - 2 * m'; let r' := l' * L'
    let A' : Pt := (-l', 0); let C' : Pt := (L', 0); let D' : Pt := (0, M'); let F' : Pt := (0, β')
    let U' : Pt := (-l' ^ 2, L' * M'); let V' : Pt := (L' ^ 2, l' * M')
    M' * triAvg h' A' C' D' =
      β' * triAvg h' A' C' F' + r' * m' * (triAvg h' A' F' U' + triAvg h' C' F' V') +
      m' * (l' ^ 2 * triAvg h' D' F' U' + L' ^ 2 * triAvg h' D' F' V') := by
  intro L' M' β' r' A' C' D' F' U' V'
  have hL0' : 0 < L' := sub_pos.mpr hl1'
  have hM0' : 0 < M' := by dsimp only [M']; linarith
  have hβ0' : 0 ≤ β' := by dsimp only [β']; linarith
  let O' : Pt := (0, 0)
  have dACD : det2 A' C' D' = M' := by dsimp only [A', C', D', det2, L']; ring
  have dAOD : det2 A' O' D' = l' * M' := by dsimp only [A', O', D', det2]; ring
  have dOCD : det2 O' C' D' = L' * M' := by dsimp only [O', C', D', det2]; ring
  have dAFD : det2 A' F' D' = l' * m' := by dsimp only [A', F', D', det2, β', M']; ring
  have dCFD : det2 C' D' F' = L' * m' := by dsimp only [C', D', F', det2, β', M']; ring
  have dACF : det2 A' C' F' = β' := by dsimp only [A', C', F', det2, L']; ring
  have hAFD_sp := quad_AFD_split hl0' hl1' hm0' hh'
  have hCFD_sp := quad_CFD_split hl0' hl1' hm0' hh'
  have hACD_lr : M' * triAvg h' A' C' D' =
      l' * M' * triAvg h' A' O' D' + L' * M' * triAvg h' O' C' D' := by
    have hO_AC : O' ∈ tri A' C' D' := by
      have : O' = L' • A' + l' • C' := by ext <;> (simp [O', A', C', L']; try ring)
      rw [this]; exact tri_convex A' C' D' (tri_vertex_mem A' C' D').1
        (tri_vertex_mem A' C' D').2.1 hL0'.le hl0'.le (by dsimp only [L']; ring)
    have hsp := quad_part2 hh' (S := tri A' C' D') (u := O') (v := D')
      (by intro he; have := congrArg Prod.snd he; simp [O', D'] at this; linarith)
      (by rw [dAOD]; positivity) (by rw [dOCD]; positivity)
      (by
        ext x; constructor
        · intro hx
          obtain ⟨hAC, hCD, hDA⟩ := (tri_mem_iff_det (by rw [dACD]; positivity)).mp hx
          by_cases hx0 : x.1 ≤ 0
          · left; exact (tri_mem_iff_det (by rw [dAOD]; positivity)).mpr
              ⟨by simp [A', O', det2] at hAC ⊢; nlinarith,
               by simp [O', D', det2] at hx0 ⊢; nlinarith, hDA⟩
          · right; exact (tri_mem_iff_det (by rw [dOCD]; positivity)).mpr
              ⟨by simp [O', C', det2] at hAC ⊢; nlinarith, hCD,
               by simp [D', O', det2] at hx0 ⊢; nlinarith⟩
        · rintro (hx | hx)
          · exact tri_subset_quad (tri_convex A' C' D') (tri_vertex_mem A' C' D').1
              hO_AC (tri_vertex_mem A' C' D').2.2 hx
          · exact tri_subset_quad (tri_convex A' C' D') hO_AC
              (tri_vertex_mem A' C' D').2.1 (tri_vertex_mem A' C' D').2.2 hx)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dAOD]; positivity)).mp hx1).2.1
        have a2 := ((tri_mem_iff_det (by rw [dOCD]; positivity)).mp hx2).2.2
        unfold det2 at a1 a2 ⊢; linarith)
    rw [quad_tri_int hh' (by rw [dACD]; positivity), dACD, dAOD, dOCD] at hsp; linarith
  rcases hβ0'.eq_or_lt with hβz | hβp
  · have hFO : F' = O' := by ext <;> simp [F', O', ← hβz]
    have hM_eq : M' = m' := by dsimp only [β', M'] at hβz ⊢; linarith
    have h1 : triAvg h' A' O' D' = triAvg h' A' F' D' := by rw [hFO]
    have h2 : triAvg h' O' C' D' = triAvg h' C' D' F' := by rw [hFO, triAvg_cyc hh', triAvg_cyc hh']
    rw [hACD_lr, ← hβz, zero_mul, zero_add, h1, h2]
    rw [show l' * M' = l' * m' by rw [hM_eq], show L' * M' = L' * m' by rw [hM_eq],
      hAFD_sp, hCFD_sp]
    dsimp only [r']; ring
  · have dAOF : det2 A' O' F' = l' * β' := by dsimp only [A', O', F', det2]; ring
    have dOCF : det2 O' C' F' = L' * β' := by dsimp only [O', C', F', det2]; ring
    have hF_OD : F' ∈ tri A' O' D' := by
      have : F' = (1 - β' / M') • O' + (β' / M') • D' := by
        ext <;> simp [F', O', D']; field_simp [hM0'.ne']
      rw [this]; exact tri_convex A' O' D' (tri_vertex_mem A' O' D').2.1
        (tri_vertex_mem A' O' D').2.2 (by rw [sub_nonneg, div_le_one hM0']; dsimp only [β', M']; linarith)
        (div_nonneg hβp.le hM0'.le) (sub_add_cancel _ _)
    have hF_OD' : F' ∈ tri O' C' D' := by
      have : F' = (1 - β' / M') • O' + (β' / M') • D' := by
        ext <;> simp [F', O', D']; field_simp [hM0'.ne']
      rw [this]; exact tri_convex O' C' D' (tri_vertex_mem O' C' D').1
        (tri_vertex_mem O' C' D').2.2 (by rw [sub_nonneg, div_le_one hM0']; dsimp only [β', M']; linarith)
        (div_nonneg hβp.le hM0'.le) (sub_add_cancel _ _)
    have hO_AC' : O' ∈ tri A' C' F' := by
      have : O' = L' • A' + l' • C' := by ext <;> (simp [O', A', C', L']; try ring)
      rw [this]; exact tri_convex A' C' F' (tri_vertex_mem A' C' F').1
        (tri_vertex_mem A' C' F').2.1 hL0'.le hl0'.le (by dsimp only [L']; ring)
    have hAOD_sp : l' * M' * triAvg h' A' O' D' =
        l' * β' * triAvg h' A' O' F' + l' * m' * triAvg h' A' F' D' := by
      have hsp := quad_part2 hh' (S := tri A' O' D') (u := A') (v := F')
        (by intro he; have := congrArg Prod.fst he; simp [A', F'] at this; linarith)
        (by rw [dAOF]; positivity) (by rw [dAFD]; positivity)
        (by
          ext x; constructor
          · intro hx
            obtain ⟨hAO, hOD, hDA⟩ := (tri_mem_iff_det (by rw [dAOD]; positivity)).mp hx
            by_cases hAF : 0 ≤ det2 A' F' x
            · right; exact (tri_mem_iff_det (by rw [dAFD]; positivity)).mpr
                ⟨hAF, by simp [F', D', O', det2, β', M'] at hOD ⊢; nlinarith, hDA⟩
            · left; exact (tri_mem_iff_det (by rw [dAOF]; positivity)).mpr
                ⟨hAO, by simp [O', F', D', det2, β', M'] at hOD ⊢; nlinarith,
                 by unfold det2 at hAF ⊢; linarith⟩
          · rintro (hx | hx)
            · exact tri_subset_quad (tri_convex A' O' D') (tri_vertex_mem A' O' D').1
                (tri_vertex_mem A' O' D').2.1 hF_OD hx
            · exact tri_subset_quad (tri_convex A' O' D') (tri_vertex_mem A' O' D').1
                hF_OD (tri_vertex_mem A' O' D').2.2 hx)
        (fun x hx1 hx2 => by
          have a1 := ((tri_mem_iff_det (by rw [dAOF]; positivity)).mp hx1).2.2
          have a2 := ((tri_mem_iff_det (by rw [dAFD]; positivity)).mp hx2).1
          unfold det2 at a1 a2 ⊢; linarith)
      rw [quad_tri_int hh' (by rw [dAOD]; positivity), dAOD, dAOF, dAFD] at hsp; linarith
    have hOCD_sp : L' * M' * triAvg h' O' C' D' =
        L' * β' * triAvg h' O' C' F' + L' * m' * triAvg h' C' D' F' := by
      have hsp := quad_part2 hh' (S := tri O' C' D') (u := C') (v := F')
        (by intro he; have := congrArg Prod.fst he; simp [C', F', L'] at this; linarith)
        (by rw [dOCF]; positivity) (by rw [dCFD]; positivity)
        (by
          ext x; constructor
          · intro hx
            obtain ⟨hOC, hCD, hDO⟩ := (tri_mem_iff_det (by rw [dOCD]; positivity)).mp hx
            by_cases hFC : 0 ≤ det2 F' C' x
            · right; exact (tri_mem_iff_det (by rw [dCFD]; positivity)).mpr
                ⟨hCD, by simp [D', F', O', det2, β', M'] at hDO ⊢; nlinarith, hFC⟩
            · left; exact (tri_mem_iff_det (by rw [dOCF]; positivity)).mpr
                ⟨hOC, by unfold det2 at hFC ⊢; linarith,
                 by simp [F', O', D', det2, β', M'] at hDO ⊢; nlinarith⟩
          · rintro (hx | hx)
            · exact tri_subset_quad (tri_convex O' C' D') (tri_vertex_mem O' C' D').1
                (tri_vertex_mem O' C' D').2.1 hF_OD' hx
            · exact tri_subset_quad (tri_convex O' C' D') (tri_vertex_mem O' C' D').2.1
                (tri_vertex_mem O' C' D').2.2 hF_OD' hx)
        (fun x hx1 hx2 => by
          have a1 := ((tri_mem_iff_det (by rw [dOCF]; positivity)).mp hx1).2.1
          have a2 := ((tri_mem_iff_det (by rw [dCFD]; positivity)).mp hx2).2.2
          unfold det2 at a1 a2 ⊢; linarith)
      rw [quad_tri_int hh' (by rw [dOCD]; positivity), dOCD, dOCF, dCFD] at hsp; linarith
    have hACF_sp : β' * triAvg h' A' C' F' =
        l' * β' * triAvg h' A' O' F' + L' * β' * triAvg h' O' C' F' := by
      have hsp := quad_part2 hh' (S := tri A' C' F') (u := O') (v := F')
        (by intro he; have := congrArg Prod.snd he; simp [O', F'] at this; linarith)
        (by rw [dAOF]; positivity) (by rw [dOCF]; positivity)
        (by
          ext x; constructor
          · intro hx
            obtain ⟨hAC, hCF, hFA⟩ := (tri_mem_iff_det (by rw [dACF]; positivity)).mp hx
            by_cases hx0 : x.1 ≤ 0
            · left; exact (tri_mem_iff_det (by rw [dAOF]; positivity)).mpr
                ⟨by simp [A', O', det2] at hAC ⊢; nlinarith,
                 by simp [O', F', det2] at hx0 ⊢; nlinarith, hFA⟩
            · right; exact (tri_mem_iff_det (by rw [dOCF]; positivity)).mpr
                ⟨by simp [O', C', det2] at hAC ⊢; nlinarith, hCF,
                 by simp [F', O', det2] at hx0 ⊢; nlinarith⟩
          · rintro (hx | hx)
            · exact tri_subset_quad (tri_convex A' C' F') (tri_vertex_mem A' C' F').1
                hO_AC' (tri_vertex_mem A' C' F').2.2 hx
            · exact tri_subset_quad (tri_convex A' C' F') hO_AC'
                (tri_vertex_mem A' C' F').2.1 (tri_vertex_mem A' C' F').2.2 hx)
        (fun x hx1 hx2 => by
          have a1 := ((tri_mem_iff_det (by rw [dAOF]; positivity)).mp hx1).2.1
          have a2 := ((tri_mem_iff_det (by rw [dOCF]; positivity)).mp hx2).2.2
          unfold det2 at a1 a2 ⊢; linarith)
      rw [quad_tri_int hh' (by rw [dACF]; positivity), dACF, dAOF, dOCF] at hsp; linarith
    rw [hACD_lr, hAOD_sp, hOCD_sp, hAFD_sp, hCFD_sp, hACF_sp]
    dsimp only [r']; ring

private lemma quad_BDV_split {l' m' : ℝ} (hl1' : l' < 1) (hm0' : 0 < m') (hm2' : m' ≤ 1 / 2)
    {h' : Pt → ℝ} (hh' : Continuous h') :
    let L' := 1 - l'; let M' := 1 - m'; let β' := 1 - 2 * m'
    let B' : Pt := (0, -m'); let D' : Pt := (0, M'); let F' : Pt := (0, β')
    let V' : Pt := (L' ^ 2, l' * M')
    triAvg h' B' D' V' = M' * triAvg h' B' F' V' + m' * triAvg h' D' F' V' := by
  intro L' M' β' B' D' F' V'
  have hL0' : 0 < L' := sub_pos.mpr hl1'
  have hM0' : 0 < M' := by dsimp only [M']; linarith
  have dBDV : det2 B' V' D' = L' ^ 2 := by dsimp only [B', V', D', det2, L', M']; ring
  have dBFV : det2 B' V' F' = L' ^ 2 * M' := by dsimp only [B', V', F', det2, β', L', M']; ring
  have dDFV : det2 D' F' V' = L' ^ 2 * m' := by dsimp only [D', F', V', det2, β', L', M']; ring
  have hsp := quad_part2 hh' (S := tri B' V' D') (u := F') (v := V')
    (by intro he; have := congrArg Prod.fst he; simp [F', V'] at this; nlinarith)
    (by rw [dBFV]; positivity) (by rw [dDFV]; positivity)
    (by
      ext x; constructor
      · intro hx
        obtain ⟨hBV, hVD, hDB⟩ := (tri_mem_iff_det (by rw [dBDV]; positivity)).mp hx
        by_cases hVF : 0 ≤ det2 V' F' x
        · left; exact (tri_mem_iff_det (by rw [dBFV]; positivity)).mpr
            ⟨hBV, hVF, by simp [F', B', D', det2, β', M'] at hDB ⊢; nlinarith⟩
        · right; exact (tri_mem_iff_det (by rw [dDFV]; positivity)).mpr
            ⟨by simp [D', F', B', det2, β', M'] at hDB ⊢; nlinarith,
             by unfold det2 at hVF ⊢; linarith, hVD⟩
      · rintro (hx | hx)
        · obtain ⟨hBV, hVF, hFB⟩ := (tri_mem_iff_det (by rw [dBFV]; positivity)).mp hx
          exact (tri_mem_iff_det (by rw [dBDV]; positivity)).mpr
            ⟨hBV, by simp [V', D', F', B', det2, β', L', M'] at hBV hVF hFB ⊢; nlinarith,
             by simp [D', B', F', det2, β', M'] at hFB ⊢; nlinarith⟩
        · obtain ⟨hDF, hFV, hVD⟩ := (tri_mem_iff_det (by rw [dDFV]; positivity)).mp hx
          exact (tri_mem_iff_det (by rw [dBDV]; positivity)).mpr
            ⟨by simp [B', V', D', F', det2, β', L', M'] at hDF hFV hVD ⊢; nlinarith,
             hVD, by simp [D', B', F', det2, β', M'] at hDF ⊢; nlinarith⟩)
    (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det (by rw [dBFV]; positivity)).mp hx1).2.1
      have a2 := ((tri_mem_iff_det (by rw [dDFV]; positivity)).mp hx2).2.1
      unfold det2 at a1 a2 ⊢; linarith)
  rw [quad_tri_int hh' (by rw [dBDV]; positivity), dBDV, dBFV, dDFV] at hsp
  rw [triAvg_swap B' V' D', triAvg_swap B' V' F'] at hsp
  have hLsq : 0 < L' ^ 2 := sq_pos_of_pos hL0'
  nlinarith [hsp]

private lemma quad_fan_U {l' m' : ℝ} (hl0' : 0 < l') (hl1' : l' < 1) (hm0' : 0 < m') (hm2' : m' ≤ 1 / 2)
    {h' : Pt → ℝ} (hh' : Continuous h') :
    let L' := 1 - l'; let M' := 1 - m'; let r' := l' * L'
    let A' : Pt := (-l', 0); let B' : Pt := (0, -m'); let C' : Pt := (L', 0); let D' : Pt := (0, M')
    let U' : Pt := (-l' ^ 2, L' * M')
    2 * ∫ x in Q l' m', h' x =
      r' * triAvg h' A' B' U' + (L' ^ 2 + l' * m') * triAvg h' B' C' U' +
      l' * M' * triAvg h' C' D' U' := by
  intro L' M' r' A' B' C' D' U'
  have hL0' : 0 < L' := sub_pos.mpr hl1'
  have hM0' : 0 < M' := by dsimp only [M']; linarith
  have hK' : Convex ℝ (Q l' m') := Q_convex l' m'
  have hA' : A' ∈ Q l' m' := by dsimp only [Q, A', det2, L', M', mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hB' : B' ∈ Q l' m' := by dsimp only [Q, B', det2, L', M', mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC' : C' ∈ Q l' m' := by dsimp only [Q, C', det2, L', M', mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hD' : D' ∈ Q l' m' := by dsimp only [Q, D', det2, L', M', mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hU' : U' ∈ Q l' m' := by
    have : U' = l' • A' + L' • D' := by ext <;> (simp [U', A', D', L']; try ring)
    rw [this]; exact hK' hA' hD' hl0'.le hL0'.le (by dsimp only [L']; ring)
  have dABU : det2 A' B' U' = r' := by dsimp only [A', B', U', det2, r', L', M']; ring
  have dBCU : det2 B' C' U' = L' ^ 2 + l' * m' := by dsimp only [B', C', U', det2, L', M']; ring
  have dCDU : det2 C' D' U' = l' * M' := by dsimp only [C', D', U', det2, L', M']; ring
  have h12 : Q l' m' = (tri A' B' U' ∪ tri B' C' U') ∪ tri C' D' U' := by
    ext x; constructor
    · intro ⟨e1, e2, e3, e4⟩
      by_cases hBU : 0 ≤ det2 B' U' x
      · left; left; exact (tri_mem_iff_det (by rw [dABU]; positivity)).mpr
          ⟨e1, hBU, by simp [U', A', det2, L', M'] at e4 ⊢; nlinarith⟩
      · by_cases hCU : 0 ≤ det2 C' U' x
        · left; right; exact (tri_mem_iff_det (by rw [dBCU]; positivity)).mpr
            ⟨e2, hCU, by have : det2 U' B' x = -det2 B' U' x := by unfold det2; ring
                         linarith⟩
        · right; exact (tri_mem_iff_det (by rw [dCDU]; positivity)).mpr
            ⟨e3, by simp [D', U', det2, L', M'] at e4 ⊢; nlinarith,
             by have : det2 U' C' x = -det2 C' U' x := by unfold det2; ring
                linarith⟩
    · rintro ((hx | hx) | hx)
      · exact tri_subset_quad hK' hA' hB' hU' hx
      · exact tri_subset_quad hK' hB' hC' hU' hx
      · exact tri_subset_quad hK' hC' hD' hU' hx
  have hI12 : ∫ x in tri A' B' U' ∪ tri B' C' U', h' x =
      (r' / 2) * triAvg h' A' B' U' + ((L' ^ 2 + l' * m') / 2) * triAvg h' B' C' U' := by
    have hsp := quad_part2 hh' (S := tri A' B' U' ∪ tri B' C' U') (u := B') (v := U')
      (by intro he; have := congrArg Prod.snd he; simp [B', U'] at this; nlinarith)
      (by rw [dABU]; positivity) (by rw [dBCU]; positivity) rfl
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dABU]; positivity)).mp hx1).2.1
        have a2 := ((tri_mem_iff_det (by rw [dBCU]; positivity)).mp hx2).2.2
        have hneg : det2 U' B' x = -det2 B' U' x := by unfold det2; ring
        linarith)
    rw [dABU, dBCU] at hsp; exact hsp
  have hdisj : AEDisjoint volume (tri A' B' U' ∪ tri B' C' U') (tri C' D' U') := by
    refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_)
      (det_line_null (p := C') (q := U') (by
        intro he; have := congrArg Prod.snd he; simp [C', U'] at this
        rcases this with h | h <;> linarith))
    have a2 := ((tri_mem_iff_det (by rw [dCDU]; positivity)).mp hx2).2.2
    have hneg : det2 U' C' x = -det2 C' U' x := by unfold det2; ring
    change det2 C' U' x = 0
    rcases hx1 with h1 | h1
    · obtain ⟨s, hs, rfl⟩ := h1
      have hval : det2 U' C' (triMap A' B' U' s) =
          -(1 - s.1 - s.2) * (L' * M') - s.1 * (L' ^ 2 + l' * m') := by
        simp [triMap, A', B', C', U', det2, L', M']; ring
      have hnonpos : det2 U' C' (triMap A' B' U' s) ≤ 0 := by
        rw [hval]
        have h1' : 0 ≤ (1 - s.1 - s.2) * (L' * M') :=
          mul_nonneg (by linarith [hs.2.2]) (by positivity)
        have h2' : 0 ≤ s.1 * (L' ^ 2 + l' * m') :=
          mul_nonneg hs.1 (by positivity)
        linarith
      linarith
    · have a1 := ((tri_mem_iff_det (by rw [dBCU]; positivity)).mp h1).2.1
      linarith
  have hi_on (S : Set Pt) (hS : IsCompact S) : IntegrableOn h' S :=
    hh'.continuousOn.integrableOn_compact hS
  have htot : ∫ x in Q l' m', h' x =
      (∫ x in tri A' B' U' ∪ tri B' C' U', h' x) + ∫ x in tri C' D' U', h' x := by
    rw [h12, setIntegral_union₀ hdisj (tri_measurable _ _ _).nullMeasurableSet
      ((hi_on _ (tri_compact _ _ _)).union (hi_on _ (tri_compact _ _ _)))
      (hi_on _ (tri_compact _ _ _))]
  rw [hI12, quad_tri_int hh' (by rw [dCDU]; positivity), dCDU] at htot
  linarith

private lemma quad_BCD_split {l' m' : ℝ} (hl0' : 0 < l') (hl1' : l' < 1) (_hm0' : 0 < m') (hm2' : m' ≤ 1 / 2)
    {h' : Pt → ℝ} (hh' : Continuous h') :
    let L' := 1 - l'; let M' := 1 - m'
    let B' : Pt := (0, -m'); let C' : Pt := (L', 0); let D' : Pt := (0, M')
    let V' : Pt := (L' ^ 2, l' * M')
    triAvg h' B' C' D' = l' * triAvg h' B' C' V' + L' * triAvg h' B' D' V' := by
  intro L' M' B' C' D' V'
  have hL0' : 0 < L' := sub_pos.mpr hl1'
  have hM0' : 0 < M' := by dsimp only [M']; linarith
  have dBCD : det2 B' C' D' = L' := by dsimp only [B', C', D', det2, L', M']; ring
  have dBCV : det2 B' C' V' = l' * L' := by dsimp only [B', C', V', det2, L', M']; ring
  have dBDV : det2 B' V' D' = L' ^ 2 := by dsimp only [B', V', D', det2, L', M']; ring
  have hsp := quad_part2 hh' (S := tri B' C' D') (u := B') (v := V')
    (by intro he; have := congrArg Prod.fst he; simp [B', V'] at this; nlinarith)
    (by rw [dBCV]; positivity) (by rw [dBDV]; positivity)
    (by
      ext x; constructor
      · intro hx
        obtain ⟨hBC, hCD, hDB⟩ := (tri_mem_iff_det (by rw [dBCD]; positivity)).mp hx
        by_cases hBV : 0 ≤ det2 B' V' x
        · right; exact (tri_mem_iff_det (by rw [dBDV]; positivity)).mpr
            ⟨hBV, by simp [V', D', C', det2, L', M'] at hCD ⊢; nlinarith, hDB⟩
        · left; exact (tri_mem_iff_det (by rw [dBCV]; positivity)).mpr
            ⟨hBC, by simp [C', V', D', det2, L', M'] at hCD ⊢; nlinarith,
             by unfold det2 at hBV ⊢; linarith⟩
      · rintro (hx | hx)
        · obtain ⟨hBC, hCV, hVB⟩ := (tri_mem_iff_det (by rw [dBCV]; positivity)).mp hx
          exact (tri_mem_iff_det (by rw [dBCD]; positivity)).mpr
            ⟨hBC, by simp [C', D', V', det2, L', M'] at hCV ⊢; nlinarith,
             by simp [D', B', C', V', det2, L', M'] at hBC hCV hVB ⊢; nlinarith⟩
        · obtain ⟨hBV, hVD, hDB⟩ := (tri_mem_iff_det (by rw [dBDV]; positivity)).mp hx
          exact (tri_mem_iff_det (by rw [dBCD]; positivity)).mpr
            ⟨by simp [B', C', D', V', det2, L', M'] at hBV hVD hDB ⊢; nlinarith,
             by simp [C', D', V', det2, L', M'] at hVD ⊢; nlinarith, hDB⟩)
    (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det (by rw [dBCV]; positivity)).mp hx1).2.2
      have a2 := ((tri_mem_iff_det (by rw [dBDV]; positivity)).mp hx2).1
      unfold det2 at a1 a2 ⊢; linarith)
  rw [quad_tri_int hh' (by rw [dBCD]; positivity), dBCD, dBCV, dBDV, triAvg_swap B' V' D'] at hsp
  nlinarith

/-- Core normalized step: assuming `[AEB] = [CEB] = 0` and `[BCD] ≤ 2 ∫_Q h`,
Grunspan's 6 explicit tableaux force `0 ≤ 2 ∫_Q h`. -/
private lemma quad_dual_step {l' m' : ℝ} (hl0' : 0 < l') (hl1' : l' < 1) (hm0' : 0 < m') (hm2' : m' ≤ 1 / 2)
    {h' : Pt → ℝ} (hh' : Continuous h')
    (hH' : ∀ x : Fin 3 → Pt, (∀ i, x i ∈ Q l' m') →
      (∑ i, x i) = (3 : ℝ) • ((1 - 2 * l') / 3, (1 - 2 * m') / 3) → 0 ≤ ∑ i, h' (x i))
    (hnorm : triAvg h' (-l', 0) (1 - 2 * l', 0) (0, -m') = 0 ∧
             triAvg h' (1 - l', 0) (1 - 2 * l', 0) (0, -m') = 0)
    (hY_le : triAvg h' (0, -m') (1 - l', 0) (0, 1 - m') ≤ 2 * ∫ x in Q l' m', h' x) :
    0 ≤ 2 * ∫ x in Q l' m', h' x := by
    let L' := 1 - l'; let M' := 1 - m'
    let α' := 1 - 2 * l'; let β' := 1 - 2 * m'; let r' := l' * L'
    let A' : Pt := (-l', 0); let B' : Pt := (0, -m'); let C' : Pt := (L', 0); let D' : Pt := (0, M')
    let E' : Pt := (α', 0); let F' : Pt := (0, β')
    let U' : Pt := (-l' ^ 2, L' * M'); let V' : Pt := (L' ^ 2, l' * M')
    have hL0' : 0 < L' := sub_pos.mpr hl1'
    have hM0' : 0 < M' := by dsimp only [M']; linarith
    have hβ0' : 0 ≤ β' := by dsimp only [β']; linarith
    have hK' : Convex ℝ (Q l' m') := Q_convex l' m'
    have hA' : A' ∈ Q l' m' := by dsimp only [Q, A', det2, L', M', mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hB' : B' ∈ Q l' m' := by dsimp only [Q, B', det2, L', M', mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hC' : C' ∈ Q l' m' := by dsimp only [Q, C', det2, L', M', mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hD' : D' ∈ Q l' m' := by dsimp only [Q, D', det2, L', M', mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hE' : E' ∈ Q l' m' := by
      have : E' = l' • A' + L' • C' := by ext <;> (simp [E', A', C', α', L']; try ring)
      rw [this]; exact hK' hA' hC' hl0'.le hL0'.le (by dsimp only [L']; ring)
    have hF' : F' ∈ Q l' m' := by
      have : F' = m' • B' + M' • D' := by ext <;> (simp [F', B', D', β', M']; try ring)
      rw [this]; exact hK' hB' hD' hm0'.le hM0'.le (by dsimp only [M']; ring)
    have hU' : U' ∈ Q l' m' := by
      have : U' = l' • A' + L' • D' := by ext <;> (simp [U', A', D', L']; try ring)
      rw [this]; exact hK' hA' hD' hl0'.le hL0'.le (by dsimp only [L']; ring)
    have hV' : V' ∈ Q l' m' := by
      have : V' = L' • C' + l' • D' := by ext <;> (simp [V', C', D', L']; try ring)
      rw [this]; exact hK' hC' hD' hL0'.le hl0'.le (by dsimp only [L']; ring)
    have hACF_sum : A' + C' + F' = (3 : ℝ) • ((1 - 2 * l') / 3, (1 - 2 * m') / 3) := by
      ext <;> simp [A', C', F', β', L'] <;> ring
    have hAFC_sum : A' + F' + C' = (3 : ℝ) • ((1 - 2 * l') / 3, (1 - 2 * m') / 3) := by
      ext <;> simp [A', C', F', β', L'] <;> ring
    have hBUV_sum : B' + U' + V' = (3 : ℝ) • ((1 - 2 * l') / 3, (1 - 2 * m') / 3) := by
      ext <;> simp [B', U', V', L', M'] <;> ring
    have hAEB0 : triAvg h' A' E' B' = 0 := hnorm.1
    have hCEB0 : triAvg h' C' E' B' = 0 := hnorm.2
    have dABC : det2 A' B' C' = m' := by dsimp only [A', B', C', det2, L']; ring
    have dACD : det2 A' C' D' = M' := by dsimp only [A', C', D', det2, L']; ring
    have dABE : det2 A' B' E' = L' * m' := by dsimp only [A', B', E', det2, α', L']; ring
    have dEBC : det2 E' B' C' = l' * m' := by dsimp only [E', B', C', det2, α', L']; ring
    let k := 2 * ∫ x in Q l' m', h' x
    let p := triAvg h' D' F' U'
    let q := triAvg h' D' F' V'
    let v := triAvg h' B' F' V'
    let S := l' ^ 2 * p + L' ^ 2 * q
    let Y := triAvg h' B' C' D'
    let d₀ := triAvg h' B' D' V'
    have hswap (P Q R : Pt) : triAvg h' P Q R = triAvg h' P R Q := triAvg_swap P Q R
    have hcyc (P Q R : Pt) : triAvg h' P Q R = triAvg h' Q R P := triAvg_cyc hh' P Q R
    -- Step 1: `[ABC] = 0` from `ABC = ABE ∪ EBC`.
    have hE_tri : E' ∈ tri A' B' C' := by
      have : E' = l' • A' + L' • C' := by ext <;> (simp [E', A', C', α', L']; try ring)
      rw [this]; exact tri_convex A' B' C' (tri_vertex_mem A' B' C').1
        (tri_vertex_mem A' B' C').2.2 hl0'.le hL0'.le (by dsimp only [L']; ring)
    have hABC0 : triAvg h' A' B' C' = 0 := by
      have hsp := quad_part2 hh' (S := tri A' B' C') (u := E') (v := B')
        (by intro he; have := congrArg Prod.snd he; simp [E', B'] at this; linarith)
        (by rw [dABE]; positivity) (by rw [dEBC]; positivity)
        (by
          ext x; constructor
          · intro hx
            obtain ⟨c1, c2, c3⟩ := (tri_mem_iff_det (by rw [dABC]; positivity)).mp hx
            by_cases hsign : 0 ≤ det2 E' B' x
            · right; exact (tri_mem_iff_det (by rw [dEBC]; positivity)).mpr
                ⟨hsign, c2, by simp [C', E', A', det2, α', L'] at c3 ⊢; nlinarith⟩
            · left; exact (tri_mem_iff_det (by rw [dABE]; positivity)).mpr
                ⟨c1, by unfold det2 at hsign ⊢; linarith,
                 by simp [E', A', C', det2, α', L'] at c3 ⊢; nlinarith⟩
          · rintro (hx | hx)
            · exact tri_subset_quad (tri_convex A' B' C') (tri_vertex_mem A' B' C').1
                (tri_vertex_mem A' B' C').2.1 hE_tri hx
            · exact tri_subset_quad (tri_convex A' B' C') hE_tri
                (tri_vertex_mem A' B' C').2.1 (tri_vertex_mem A' B' C').2.2 hx)
        (fun x hx1 hx2 => by
          have a1 := ((tri_mem_iff_det (by rw [dABE]; positivity)).mp hx1).2.1
          have a2 := ((tri_mem_iff_det (by rw [dEBC]; positivity)).mp hx2).1
          unfold det2 at a1 a2 ⊢; linarith)
      have h1' : triAvg h' A' B' E' = 0 := by rw [hswap A' B' E']; exact hAEB0
      have h2' : triAvg h' E' B' C' = 0 := by rw [hcyc E' B' C', hcyc B' C' E']; exact hCEB0
      rw [quad_tri_int hh' (by rw [dABC]; positivity), dABC, dABE, dEBC, h1', h2'] at hsp
      nlinarith
    -- Step 2: 6 explicit tableaux from Grunspan prop:three.
    have htab1 : triAvg h' A' F' U' + triAvg h' C' F' V' ≥ 0 := by
      have ht := triAvg_tableau hK' hh' hH'
        ⟨hA', hB', hC'⟩ ⟨hF', hU', hA'⟩ ⟨hC', hV', hF'⟩
        hAFC_sum hBUV_sum (by ext <;> simp [C', A', F', β', L'] <;> ring)
      rw [hABC0, zero_add, hswap F' U' A', hcyc F' A' U', hswap A' U' F',
        show triAvg h' C' V' F' = triAvg h' C' F' V' from hswap _ _ _] at ht
      exact ht
    have htab2 : triAvg h' A' C' F' ≥ 0 := by
      have ht := triAvg_tableau hK' hh' hH'
        ⟨hA', hC', hF'⟩ ⟨hC', hF', hA'⟩ ⟨hF', hA', hC'⟩
        hACF_sum (by ext <;> simp [C', F', A', β', L'] <;> ring)
        (by ext <;> simp [F', A', C', β', L'] <;> ring)
      rw [← hcyc A' C' F', ← hcyc C' F' A', ← hcyc A' C' F'] at ht
      linarith
    have hABU_ge : triAvg h' A' B' U' ≥ -q := by
      have ht := triAvg_tableau hK' hh' hH'
        ⟨hA', hB', hU'⟩ ⟨hC', hE', hB'⟩ ⟨hF', hD', hV'⟩
        hACF_sum (by ext <;> simp [B', E', D', α', M'] <;> ring)
        (by ext <;> simp [U', B', V', L', M'] <;> ring)
      rw [hCEB0, add_zero, hcyc F' D' V', hswap D' V' F'] at ht
      dsimp only [q]; linarith
    have hBCU_ge : triAvg h' B' C' U' ≥ -q := by
      have ht := triAvg_tableau hK' hh' hH'
        ⟨hC', hB', hU'⟩ ⟨hA', hE', hB'⟩ ⟨hF', hD', hV'⟩
        (by ext <;> simp [C', A', F', β', L'] <;> ring)
        (by ext <;> simp [B', E', D', α', M'] <;> ring)
        (by ext <;> simp [U', B', V', L', M'] <;> ring)
      rw [hAEB0, add_zero, hcyc C' B' U', hswap B' U' C', hcyc F' D' V', hswap D' V' F'] at ht
      dsimp only [q]; linarith
    have hCDU_ge : triAvg h' C' D' U' ≥ -v := by
      have ht := triAvg_tableau hK' hh' hH'
        ⟨hC', hD', hU'⟩ ⟨hA', hE', hB'⟩ ⟨hF', hB', hV'⟩
        (by ext <;> simp [C', A', F', β', L'] <;> ring)
        (by ext <;> simp [D', E', B', α', M'] <;> ring)
        (by ext <;> simp [U', B', V', L', M'] <;> ring)
      rw [hAEB0, add_zero, hcyc F' B' V', hswap B' V' F'] at ht
      dsimp only [v]; linarith
    have hBCV_ge : triAvg h' B' C' V' ≥ -p := by
      have ht := triAvg_tableau hK' hh' hH'
        ⟨hC', hB', hV'⟩ ⟨hA', hE', hB'⟩ ⟨hF', hD', hU'⟩
        (by ext <;> simp [C', A', F', β', L'] <;> ring)
        (by ext <;> simp [B', E', D', α', M'] <;> ring)
        (by ext <;> simp [V', B', U', L', M'] <;> ring)
      rw [hAEB0, add_zero, hcyc C' B' V', hswap B' V' C', hcyc F' D' U', hswap D' U' F'] at ht
      dsimp only [p]; linarith
    -- Step 3: Lower bound `k ≥ m' * S`.
    have hk_ACD : k = M' * triAvg h' A' C' D' := by
      have hsp := quad_part2 hh' (S := Q l' m') (u := A') (v := C')
        (by intro he; have := congrArg Prod.fst he; simp [A', C', L'] at this; linarith)
        (by rw [dABC]; positivity) (by rw [dACD]; positivity)
        (by
          ext x; constructor
          · intro hx
            by_cases hy : x.2 ≤ 0
            · left; exact (tri_mem_iff_det (by rw [dABC]; positivity)).mpr
                ⟨hx.1, hx.2.1, by simp [C', A', det2, L'] at *; nlinarith⟩
            · right; exact (tri_mem_iff_det (by rw [dACD]; positivity)).mpr
                ⟨by simp [A', C', det2, L'] at *; nlinarith, hx.2.2.1, hx.2.2.2⟩
          · rintro (hx | hx)
            · exact tri_subset_quad hK' hA' hB' hC' hx
            · exact tri_subset_quad hK' hA' hC' hD' hx)
        (fun x hx1 hx2 => by
          have a1 := ((tri_mem_iff_det (by rw [dABC]; positivity)).mp hx1).2.2
          have a2 := ((tri_mem_iff_det (by rw [dACD]; positivity)).mp hx2).1
          unfold det2 at a1 a2 ⊢; linarith)
      rw [dABC, dACD, hABC0] at hsp; dsimp only [k]; linarith
    have hACD_split : M' * triAvg h' A' C' D' =
        β' * triAvg h' A' C' F' + r' * m' * (triAvg h' A' F' U' + triAvg h' C' F' V') + m' * S :=
      quad_ACD_split hl0' hl1' hm0' hm2' hh'
    have hd₀_eq : d₀ = M' * v + m' * q := quad_BDV_split hl1' hm0' hm2' hh'
    have hfan : k = r' * triAvg h' A' B' U' + (L' ^ 2 + l' * m') * triAvg h' B' C' U' +
        l' * M' * triAvg h' C' D' U' := quad_fan_U hl0' hl1' hm0' hm2' hh'
    have hY_split : Y = l' * triAvg h' B' C' V' + L' * d₀ := quad_BCD_split hl0' hl1' hm0' hm2' hh'
    have hk_ge_neg : k ≥ -S := by
      have h1 : k ≥ -L' * q - l' * d₀ := by
        rw [hfan, hd₀_eq]
        have hcoeff : r' + (L' ^ 2 + l' * m') = L' + l' * m' := by dsimp only [r', L']; ring
        have hr_nn : 0 ≤ r' := by dsimp only [r']; positivity
        have hbc_nn : 0 ≤ L' ^ 2 + l' * m' := by positivity
        have hcd_nn : 0 ≤ l' * M' := by positivity
        nlinarith only [hABU_ge, hBCU_ge, hCDU_ge, hcoeff, hr_nn, hbc_nn, hcd_nn]
      have h2 : Y ≥ -l' * p + L' * d₀ := by
        rw [hY_split]; nlinarith only [hBCV_ge, hl0']
      dsimp only [S]
      have hsum1 : l' + L' = 1 := by dsimp only [L']; ring
      nlinarith only [h1, h2, hY_le, hl0', hL0', hsum1]
    have hk_ge_mS : k ≥ m' * S := by
      rw [hk_ACD, hACD_split]
      have hrm_nn : 0 ≤ r' * m' := by dsimp only [r']; positivity
      nlinarith only [htab1, htab2, hβ0', hrm_nn]
    nlinarith only [hk_ge_mS, hk_ge_neg, hm0']

/-- Core theorem: on `Q l m` (`0 < l < 1`, `0 < m ≤ 1/2`), every continuous `h`
nonnegative on all centered triples has nonnegative integral over `Q l m`. -/
lemma quad_dual_core {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm2 : m ≤ 1 / 2)
    {h : Pt → ℝ} (hh : Continuous h)
    (hH : ∀ x : Fin 3 → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (3 : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) :
    0 ≤ ∫ x in Q l m, h x := by
  let L := 1 - l; let M := 1 - m
  let α := 1 - 2 * l; let β := 1 - 2 * m
  have hL0 : 0 < L := sub_pos.mpr hl1
  have hM0 : 0 < M := by dsimp only [M]; linarith
  let A : Pt := (-l, 0); let B : Pt := (0, -m); let C : Pt := (L, 0); let D : Pt := (0, M)
  let E : Pt := (α, 0)
  let g : Pt := ((1 - 2 * l) / 3, (1 - 2 * m) / 3)
  have hK : Convex ℝ (Q l m) := Q_convex l m
  have hA : A ∈ Q l m := by dsimp only [Q, A, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hB : B ∈ Q l m := by dsimp only [Q, B, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC : C ∈ Q l m := by dsimp only [Q, C, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hD : D ∈ Q l m := by dsimp only [Q, D, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  -- Apply normalization and choose the smaller of `[ABD]` and `[BCD]`.
  have hKc : IsCompact (Q l m) := Q_compact hl0 hl1 hm0 (by linarith)
  let u₁ := triAvg h A E B
  let u₂ := triAvg h C E B
  let a : Pt := (3 * (u₂ - u₁), -3 * (L * u₁ + l * u₂) / M)
  let h₁ : Pt → ℝ := fun x => h x - (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2))
  have hh₁ : Continuous h₁ := hh.sub (by fun_prop)
  have hH₁ : ∀ x : Fin 3 → Pt, (∀ i, x i ∈ Q l m) → (∑ i, x i) = (3 : ℝ) • g → 0 ≤ ∑ i, h₁ (x i) := by
    intro x hx hs
    have hs1 : x 0 + x 1 + x 2 = (3 : ℝ) • g := by simpa [Fin.sum_univ_three] using hs
    have hlin : (a.1 * ((x 0).1 - g.1) + a.2 * ((x 0).2 - g.2)) +
        (a.1 * ((x 1).1 - g.1) + a.2 * ((x 1).2 - g.2)) +
        (a.1 * ((x 2).1 - g.1) + a.2 * ((x 2).2 - g.2)) = 0 := by
      have h1 := congrArg Prod.fst hs1
      have h2 := congrArg Prod.snd hs1
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      linarith [mul_eq_zero_of_right a.1 (show (x 0).1 + (x 1).1 + (x 2).1 - 3 * g.1 = 0 by linarith),
                mul_eq_zero_of_right a.2 (show (x 0).2 + (x 1).2 + (x 2).2 - 3 * g.2 = 0 by linarith)]
    have h0 := hH x hx hs
    simp only [h₁, Fin.sum_univ_three] at h0 ⊢; linarith
  have hnorm₁ : triAvg h₁ A E B = 0 ∧ triAvg h₁ C E B = 0 := by
    constructor
    · rw [triAvg_sub_linear h hh a g A E B]
      change u₁ - (3 * (u₂ - u₁) * ((-l + α + 0) / 3 - α / 3) +
        -3 * (L * u₁ + l * u₂) / M * ((0 + 0 + -m) / 3 - β / 3)) = 0
      have hMne : M ≠ 0 := hM0.ne'
      field_simp [hMne]; dsimp only [α, β, L, M]; ring
    · rw [triAvg_sub_linear h hh a g C E B]
      change u₂ - (3 * (u₂ - u₁) * ((L + α + 0) / 3 - α / 3) +
        -3 * (L * u₁ + l * u₂) / M * ((0 + 0 + -m) / 3 - β / 3)) = 0
      have hMne : M ≠ 0 := hM0.ne'
      field_simp [hMne]; dsimp only [α, β, L, M]; ring
  have hsplit_lr {f : Pt → ℝ} (hf : Continuous f) :
      2 * ∫ x in Q l m, f x = l * triAvg f A B D + L * triAvg f B C D := by
    have dABD : det2 A B D = l := by dsimp only [A, B, D, det2, M]; ring
    have dBCD : det2 B C D = L := by dsimp only [B, C, D, det2, L, M]; ring
    have hQeq : Q l m = tri A B D ∪ tri B C D := by
      ext x; constructor
      · intro ⟨e1, e2, e3, e4⟩
        by_cases hx0 : x.1 ≤ 0
        · left; exact (tri_mem_iff_det (by rw [dABD]; positivity)).mpr
            ⟨e1, by simp [B, D, det2, M] at hx0 ⊢; nlinarith, e4⟩
        · right; exact (tri_mem_iff_det (by rw [dBCD]; positivity)).mpr
            ⟨e2, e3, by simp [D, B, det2, M] at hx0 ⊢; nlinarith⟩
      · rintro (hx | hx)
        · exact tri_subset_quad hK hA hB hD hx
        · exact tri_subset_quad hK hB hC hD hx
    have hdisj := tri_ae_disjoint (p₁ := A) (q₁ := B) (r₁ := D) (p₂ := B) (q₂ := C) (r₂ := D)
      (u := B) (v := D) (by intro he; have := congrArg Prod.snd he; simp [B, D] at this; linarith)
      (by rw [dABD]; positivity) (by rw [dBCD]; positivity)
      (fun x hx1 hx2 => by
        have a1 := ((tri_mem_iff_det (by rw [dABD]; positivity)).mp hx1).2.1
        have a2 := ((tri_mem_iff_det (by rw [dBCD]; positivity)).mp hx2).2.2
        unfold det2 at a1 a2 ⊢; linarith)
    rw [hQeq, setIntegral_union₀ hdisj (tri_measurable _ _ _).nullMeasurableSet
      (hf.continuousOn.integrableOn_compact (tri_compact _ _ _))
      (hf.continuousOn.integrableOn_compact (tri_compact _ _ _)),
      ← triInt_eq_setIntegral hf (by rw [dABD]; positivity),
      ← triInt_eq_setIntegral hf (by rw [dBCD]; positivity),
      triInt_eq_half_area_mul, triInt_eq_half_area_mul, dABD, dBCD,
      abs_of_pos hl0, abs_of_pos hL0]
    ring
  have hint_eq : ∫ x in Q l m, h₁ x = ∫ x in Q l m, h x := by
    have hzero : 2 * ∫ x in Q l m, (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2)) = 0 := by
      rw [hsplit_lr (by fun_prop), triAvg_affine, triAvg_affine]
      simp [A, B, C, D, g, L, M]; ring
    have heq := integral_sub (μ := (volume : Measure Pt).restrict (Q l m))
      (hh.continuousOn.integrableOn_compact hKc)
      ((by fun_prop : Continuous fun x : Pt => a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2)).continuousOn.integrableOn_compact hKc)
    change ∫ x in Q l m, (h x - (a.1 * (x.1 - g.1) + a.2 * (x.2 - g.2))) = _
    rw [heq]; linarith
  have hQlr := hsplit_lr hh₁
  rw [← hint_eq]
  suffices 0 ≤ 2 * ∫ x in Q l m, h₁ x by linarith
  by_cases hY : triAvg h₁ B C D ≤ 2 * ∫ x in Q l m, h₁ x
  · exact quad_dual_step hl0 hl1 hm0 hm2 hh₁ hH₁ hnorm₁ hY
  · -- Swap `A ↔ C` via `x ↦ -x`, turning `(l, m)` into `(1 - l, m)`.
    have hY_left : triAvg h₁ A B D ≤ 2 * ∫ x in Q l m, h₁ x := by
      have : l + L = 1 := by dsimp only [L]; ring
      nlinarith
    let flip : Pt → Pt := fun p => (-p.1, p.2)
    have hflip_mp : MeasurePreserving flip volume volume :=
      (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    have hflip_Q : flip ⁻¹' Q l m = Q L m := by
      ext ⟨x, y⟩; simp only [Q, flip, mem_preimage, mem_ofPred_eq, det2, L]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    let h₂ : Pt → ℝ := fun p => h₁ (flip p)
    have hh₂ : Continuous h₂ := hh₁.comp (continuous_fst.neg.prodMk continuous_snd)
    have hH₂ : ∀ x : Fin 3 → Pt, (∀ i, x i ∈ Q L m) →
        (∑ i, x i) = (3 : ℝ) • ((1 - 2 * L) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h₂ (x i) := by
      intro x hx hs
      refine hH₁ (fun i => flip (x i)) (fun i => by rw [← mem_preimage, hflip_Q]; exact hx i) ?_
      have h1 := congrArg Prod.fst hs
      have h2 := congrArg Prod.snd hs
      simp only [Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at h1 h2
      ext <;> simp only [Fin.sum_univ_three, flip, g, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> [linarith [show 1 - 2 * L = -(1 - 2 * l) by dsimp only [L]; ring]; linarith]
    have htri_flip (P Q R : Pt) : triAvg h₂ P Q R = triAvg h₁ (flip P) (flip Q) (flip R) := by
      unfold triAvg; congr 1
      refine setIntegral_congr_fun stdTri_compact.measurableSet fun s _ => ?_
      dsimp only [h₂]; congr 1; ext <;> (simp [triMap, flip]; try ring)
    have hnorm₂ : triAvg h₂ (-L, 0) (1 - 2 * L, 0) (0, -m) = 0 ∧
                  triAvg h₂ (1 - L, 0) (1 - 2 * L, 0) (0, -m) = 0 := by
      constructor
      · rw [htri_flip]
        have : flip (-L, 0) = C ∧ flip (1 - 2 * L, 0) = E ∧ flip (0, -m) = B := by
          refine ⟨by ext <;> simp [flip, C], by ext <;> (simp [flip, E, α, L]; try ring), by ext <;> simp [flip, B]⟩
        rw [this.1, this.2.1, this.2.2]; exact hnorm₁.2
      · rw [htri_flip]
        have : flip (1 - L, 0) = A ∧ flip (1 - 2 * L, 0) = E ∧ flip (0, -m) = B := by
          refine ⟨by ext <;> simp [flip, A, L], by ext <;> (simp [flip, E, α, L]; try ring), by ext <;> simp [flip, B]⟩
        rw [this.1, this.2.1, this.2.2]; exact hnorm₁.1
    have hint_flip : ∫ x in Q L m, h₂ x = ∫ x in Q l m, h₁ x := by
      have heq := hflip_mp.setIntegral_preimage_emb
        (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).measurableEmbedding h₁ (Q l m)
      rwa [hflip_Q] at heq
    have hY₂ : triAvg h₂ (0, -m) (1 - L, 0) (0, 1 - m) ≤ 2 * ∫ x in Q L m, h₂ x := by
      rw [htri_flip, hint_flip]
      have : flip (0, -m) = B ∧ flip (1 - L, 0) = A ∧ flip (0, 1 - m) = D := by
        refine ⟨by ext <;> simp [flip, B], by ext <;> simp [flip, A, L], by ext <;> simp [flip, D, M]⟩
      rw [this.1, this.2.1, this.2.2, triAvg_swap B A D, ← triAvg_cyc hh₁ A B D]
      exact hY_left
    rw [← hint_flip]
    exact quad_dual_step hL0 (by dsimp only [L]; linarith) hm0 hm2 hh₂ hH₂ hnorm₂ hY₂

lemma Q_body {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1) :
    Body (Q l m) := by
  refine ⟨Q_compact hl0 hl1 hm0 hm1, Q_convex l m, ⟨(0, 0), ?_⟩⟩
  let O := {p : Pt | 0 < det2 (-l, 0) (0, -m) p ∧ 0 < det2 (0, -m) (1 - l, 0) p ∧
                      0 < det2 (1 - l, 0) (0, 1 - m) p ∧ 0 < det2 (0, 1 - m) (-l, 0) p}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_det2_right _ _)).inter
      ((isOpen_lt continuous_const (continuous_det2_right _ _)).inter
        ((isOpen_lt continuous_const (continuous_det2_right _ _)).inter
          (isOpen_lt continuous_const (continuous_det2_right _ _))))
  have hsub : O ⊆ Q l m := fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  refine interior_maximal hsub hO ?_
  simp only [O, mem_ofPred_eq, det2]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma Q_center {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1) :
    ∫ p, p ∂uniform (volume : Measure Pt) (Q l m) = ((1 - 2 * l) / 3, (1 - 2 * m) / 3) := by
  let L := 1 - l; let M := 1 - m
  let A : Pt := (-l, 0); let B : Pt := (0, -m); let C : Pt := (L, 0); let D : Pt := (0, M)
  have hL0 : 0 < L := sub_pos.mpr hl1
  have hM0 : 0 < M := sub_pos.mpr hm1
  have hK := Q_convex l m
  have hKc := Q_compact hl0 hl1 hm0 hm1
  have hA : A ∈ Q l m := by dsimp only [Q, A, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hB : B ∈ Q l m := by dsimp only [Q, B, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hC : C ∈ Q l m := by dsimp only [Q, C, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hD : D ∈ Q l m := by dsimp only [Q, D, det2, L, M, mem_ofPred_eq]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have dABC : det2 A B C = m := by dsimp only [A, B, C, det2, L]; ring
  have dACD : det2 A C D = M := by dsimp only [A, C, D, det2, L, M]; ring
  have hQeq : Q l m = tri A B C ∪ tri A C D := by
    ext x; constructor
    · intro ⟨e1, e2, e3, e4⟩
      by_cases hy : x.2 ≤ 0
      · left; exact (tri_mem_iff_det (by rw [dABC]; positivity)).mpr
          ⟨e1, e2, by simp [C, A, det2, L] at *; nlinarith⟩
      · right; exact (tri_mem_iff_det (by rw [dACD]; positivity)).mpr
          ⟨by simp [A, C, det2, L] at *; nlinarith, e3, e4⟩
    · rintro (hx | hx)
      · exact tri_subset_quad hK hA hB hC hx
      · exact tri_subset_quad hK hA hC hD hx
  have hdisj := tri_ae_disjoint (p₁ := A) (q₁ := B) (r₁ := C) (p₂ := A) (q₂ := C) (r₂ := D)
    (u := A) (v := C) (by intro he; have := congrArg Prod.fst he; simp [A, C, L] at this; linarith)
    (by rw [dABC]; positivity) (by rw [dACD]; positivity)
    (fun x hx1 hx2 => by
      have a1 := ((tri_mem_iff_det (by rw [dABC]; positivity)).mp hx1).2.2
      have a2 := ((tri_mem_iff_det (by rw [dACD]; positivity)).mp hx2).1
      unfold det2 at a1 a2 ⊢; linarith)
  have hvol : (volume : Measure Pt).real (Q l m) = (2 : ℝ)⁻¹ := by
    have h1 := setIntegral_union₀ hdisj (tri_measurable A C D).nullMeasurableSet
      (continuous_const.continuousOn.integrableOn_compact (tri_compact A B C))
      (continuous_const.continuousOn.integrableOn_compact (tri_compact A C D))
      (f := fun _ => (1 : ℝ))
    rw [← hQeq, setIntegral_const, smul_eq_mul, mul_one,
      ← triInt_eq_setIntegral continuous_const (by rw [dABC]; positivity),
      ← triInt_eq_setIntegral continuous_const (by rw [dACD]; positivity),
      triInt_eq_half_area_mul, triInt_eq_half_area_mul, dABC, dACD,
      abs_of_pos hm0, abs_of_pos hM0] at h1
    have hc : triAvg (fun _ => (1 : ℝ)) A B C = 1 := by
      unfold triAvg; rw [setIntegral_const, smul_eq_mul, mul_one, stdTri_vol]; norm_num
    have hc2 : triAvg (fun _ => (1 : ℝ)) A C D = 1 := by
      unfold triAvg; rw [setIntegral_const, smul_eq_mul, mul_one, stdTri_vol]; norm_num
    rw [hc, hc2] at h1; dsimp only [L, M] at *; linarith
  have hlin (a : Pt) : ∫ p in Q l m, (a.1 * (p.1 - (1 - 2 * l) / 3) + a.2 * (p.2 - (1 - 2 * m) / 3)) = 0 := by
    have hfc : Continuous (fun p : Pt => a.1 * (p.1 - (1 - 2 * l) / 3) + a.2 * (p.2 - (1 - 2 * m) / 3)) := by
      fun_prop
    rw [hQeq, setIntegral_union₀ hdisj (tri_measurable A C D).nullMeasurableSet
      (hfc.continuousOn.integrableOn_compact (tri_compact A B C))
      (hfc.continuousOn.integrableOn_compact (tri_compact A C D)),
      ← triInt_eq_setIntegral hfc (by rw [dABC]; positivity),
      ← triInt_eq_setIntegral hfc (by rw [dACD]; positivity),
      triInt_eq_half_area_mul, triInt_eq_half_area_mul, dABC, dACD,
      abs_of_pos hm0, abs_of_pos hM0,
      triAvg_affine a ((1 - 2 * l) / 3, (1 - 2 * m) / 3) A B C,
      triAvg_affine a ((1 - 2 * l) / 3, (1 - 2 * m) / 3) A C D]
    simp [A, B, C, D, L, M]; ring
  have hid_int : IntegrableOn (fun p : Pt => p) (Q l m) (volume : Measure Pt) :=
    continuous_id.continuousOn.integrableOn_compact hKc
  have hpos : (volume : Measure Pt).real (Q l m) = (2 : ℝ)⁻¹ := hvol
  have hQ_ne : (volume : Measure Pt) (Q l m) ≠ 0 := by
    intro h0; have : (volume : Measure Pt).real (Q l m) = 0 := by simp [Measure.real, h0]
    linarith
  have hprob := (Q_body hl0 hl1 hm0 hm1).prob (volume : Measure Pt)
  ext
  · have h1 := hlin (1, 0); simp only [one_mul, zero_mul, add_zero] at h1
    have hsub := integral_sub (μ := (volume : Measure Pt).restrict (Q l m))
      (continuous_fst.continuousOn.integrableOn_compact hKc)
      (integrableOn_const hKc.measure_lt_top.ne (C := (1 - 2 * l) / 3))
    rw [h1, setIntegral_const, smul_eq_mul, hpos] at hsub
    rw [show (∫ p : Pt, p ∂uniform (volume : Measure Pt) (Q l m)).1 =
      ∫ p : Pt, p.1 ∂uniform (volume : Measure Pt) (Q l m) from
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (by
          rw [uniform]; exact hid_int.smul_measure (ENNReal.inv_ne_top.mpr hQ_ne))).symm]
    rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hpos, smul_eq_mul]
    linarith
  · have h1 := hlin (0, 1); simp only [zero_mul, one_mul, zero_add] at h1
    have hsub := integral_sub (μ := (volume : Measure Pt).restrict (Q l m))
      (continuous_snd.continuousOn.integrableOn_compact hKc)
      (integrableOn_const hKc.measure_lt_top.ne (C := (1 - 2 * m) / 3))
    rw [h1, setIntegral_const, smul_eq_mul, hpos] at hsub
    rw [show (∫ p : Pt, p ∂uniform (volume : Measure Pt) (Q l m)).2 =
      ∫ p : Pt, p.2 ∂uniform (volume : Measure Pt) (Q l m) from
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (by
          rw [uniform]; exact hid_int.smul_measure (ENNReal.inv_ne_top.mpr hQ_ne))).symm]
    rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hpos, smul_eq_mul]
    linarith

lemma quad_dual_all {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1)
    {h : Pt → ℝ} (hh : Continuous h)
    (hH : ∀ x : Fin 3 → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (3 : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i)) :
    0 ≤ ∫ x in Q l m, h x := by
  by_cases hm2 : m ≤ 1 / 2
  · exact quad_dual_core hl0 hl1 hm0 hm2 hh hH
  · let M := 1 - m
    let flipy : Pt → Pt := fun p => (p.1, -p.2)
    have hmp : MeasurePreserving flipy volume volume :=
      (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
    have hQ : flipy ⁻¹' Q l m = Q l M := by
      ext ⟨x, y⟩; simp only [Q, flipy, mem_preimage, mem_ofPred_eq, det2, M]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hres := quad_dual_core hl0 hl1 (by show 0 < 1 - m; linarith) (by show 1 - m ≤ 1 / 2; linarith)
      (hh.comp (continuous_fst.prodMk continuous_snd.neg))
      (fun x hx hs => hH (fun i => flipy (x i))
        (fun i => by rw [← mem_preimage, hQ]; exact hx i)
        (by
          have h1 := congrArg Prod.fst hs
          have h2 := congrArg Prod.snd hs
          simp only [Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at h1 h2
          ext <;> simp only [Fin.sum_univ_three, flipy, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul] <;> [linarith; linarith [show 1 - 2 * M = -(1 - 2 * m) by dsimp only [M]; ring]]))
    have heq := hmp.setIntegral_preimage_emb
      (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.neg ℝ)).measurableEmbedding h (Q l m)
    rw [hQ] at heq
    rwa [← heq]

/-- Every normalized convex quadrilateral `Q l m` (and every invertible affine
image of it in `ℝ²`) is `3`-completely mixable. -/
theorem quad_exact {l m : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hm0 : 0 < m) (hm1 : m < 1)
    (e : Pt ≃L[ℝ] V 2) (z : V 2) :
    Exact 3 ((fun p => z + e p) '' Q l m) := by
  let K := (fun p => z + e p) '' Q l m
  have hk0 : IsConvexBody (e '' Q l m) := (Q_body hl0 hl1 hm0 hm1).image e
  have hk : IsConvexBody K := by
    have := body_translate hk0 z; rwa [image_image] at this
  apply scalar_exact hk (by decide)
  intro f hf
  have hne : (fixedSum 3 K ((3 : ℕ) • center K)).Nonempty :=
    ⟨fun _ => center K, fun _ => center_mem hk, by simp⟩
  obtain ⟨p, hp, hmin⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne
    (show Continuous (fun x : Fin 3 → V 2 => ∑ i, f (x i)) from
      continuous_finsetSum _ fun i _ => hf.comp (continuous_apply i)).continuousOn
  refine ⟨p, hp, ?_⟩
  let val := ∑ i, f (p i)
  let h : Pt → ℝ := fun x => f (z + e x) - val / 3
  have hh : Continuous h := (hf.comp (continuous_const.add e.continuous)).sub continuous_const
  have hlaw : (uniform (volume : Measure Pt) (Q l m)).map (fun x => z + e x) = uniformOn K := by
    have : (fun x : Pt => z + e x) = (fun y => z + y) ∘ e := rfl
    rw [this, ← Measure.map_map (by fun_prop : Measurable fun y : V 2 => z + y) e.continuous.measurable,
      uniform_image (Q_body hl0 hl1 hm0 hm1) (volume : Measure Pt) volume e]
    change (uniformOn (e '' Q l m)).map (fun y => z + y) = uniformOn K
    rw [translate_uniform hk0 z]
    simp [K, image_image]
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
      integral_add (integrable_const _) he_int,
      integral_const, probReal_univ, one_smul]
    congr 1
    exact (e.toContinuousLinearMap.integral_comp_comm hid_u).trans
      (congrArg e (Q_center hl0 hl1 hm0 hm1))
  have hH : ∀ x : Fin 3 → Pt, (∀ i, x i ∈ Q l m) →
      (∑ i, x i) = (3 : ℝ) • ((1 - 2 * l) / 3, (1 - 2 * m) / 3) → 0 ≤ ∑ i, h (x i) := by
    intro x hx hs
    have hy : (fun i => z + e (x i)) ∈ fixedSum 3 K ((3 : ℕ) • center K) := by
      refine ⟨fun i => ⟨x i, hx i, rfl⟩, ?_⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← map_sum, hs, map_smul, hcent, nsmul_add]
      congr 1; exact Nat.cast_smul_eq_nsmul ℝ 3 _
    have hle := hmin hy
    change val ≤ ∑ i, f (z + e (x i)) at hle
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hpos := quad_dual_all hl0 hl1 hm0 hm1 hh hH
  have hvol_pos : (0 : ℝ) < (volume : Measure Pt).real (Q l m) := by
    have := (Q_body hl0 hl1 hm0 hm1).prob (volume : Measure Pt)
    exact ENNReal.toReal_pos (by
      intro he; have := measure_univ (μ := uniform (volume : Measure Pt) (Q l m))
      rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, he, mul_zero] at this
      exact zero_ne_one this) (Q_compact hl0 hl1 hm0 hm1).measure_lt_top.ne
  have hI : 0 ≤ ∫ y, (f y - val / 3) ∂uniformOn K := by
    rw [← hlaw, integral_map (by fun_prop : Continuous fun x : Pt => z + e x).measurable.aemeasurable
      (show Continuous (fun y : V 2 => f y - val / 3) by fun_prop).aestronglyMeasurable]
    change 0 ≤ ∫ x, h x ∂uniform (volume : Measure Pt) (Q l m)
    rw [uniform, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hvol_pos.le) hpos
  have := uniformOn_probability hk
  rw [integral_sub (int_on_body hk hf) (integrable_const _), integral_const,
    probReal_univ, one_smul] at hI
  change val ≤ ((3 : ℕ) : ℝ) * ∫ y, f y ∂uniformOn K
  push_cast; linarith

/-- Every convex quadrilateral in `ℝ²` (four vertices in cyclic order whose
diagonals are linearly independent and intersect in their open interiors) has
a `3`-completely mixable uniform distribution. -/
theorem convex_quadrilateral_three (A B C D : V 2)
    (hdiag : LinearIndependent ℝ ![C - A, D - B])
    (hcross : (openSegment ℝ A C ∩ openSegment ℝ B D).Nonempty) :
    CompletelyMixable 3 (uniformOn (convexHull ℝ ({A, B, C, D} : Set (V 2)))) := by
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
        dsimp only
        rw [hrepr]
        ext <;> simp [b.repr_self]
      right_inv := fun v => by
        have h0 : b 0 = C - A := by simp [b]
        have h1 : b 1 = D - B := by simp [b]
        have hs := b.sum_repr v
        rw [Fin.sum_univ_two, h0, h1] at hs
        exact hs }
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
    congr 1
    ext x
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
  exact (exact_iff _ hk 3).mp (quad_exact hl0 hl1 hm0 hm1 e O)

end Wang.Quad
