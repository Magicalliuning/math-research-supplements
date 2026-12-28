import SimplexLaw

/- Identification with actual Lebesgue volume, without choosing a reference simplex. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

open OMA.S_finance_convex_body_complete_mixability
open ConeRows
variable {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d))

abbrev body := convexHull ℝ (range b)
abbrev volumeLaw := uniformOn (body b)

def coords (x : E d) : Vec (d+1) := fun j => b.coord j x
def point (z : Vec (d+1)) : E d := ∑ j, z j • b j

lemma cont_coords : Continuous (coords b) :=
  continuous_pi fun j => (b.coord j).continuous_of_finiteDimensional

lemma cont_point : Continuous (point b) := by unfold point; fun_prop

lemma coords_mem {x : E d} (hx : x ∈ body b) : coords b x ∈ Δ (d+1) := by
  rw [body, b.convexHull_eq_nonneg_coord] at hx
  exact ⟨hx, b.sum_coord_apply_eq_one x⟩

lemma split_coord (x : E d) (i : Fin (d+1)) :
    coords b x i = (b.coord i).linear x + b.coord i 0 := by
  simpa only [coords, vadd_eq_add, add_zero] using (b.coord i).map_vadd (0 : E d) x

lemma coord_point_aux (z : Vec (d+1)) (i : Fin (d+1)) :
    (b.coord i).linear (point b z) = z i - (∑ j, z j) * b.coord i 0 := by
  have key (j : Fin (d+1)) :
      (b.coord i).linear (b j) = (if i = j then 1 else 0) - b.coord i 0 :=
    eq_sub_of_add_eq ((split_coord b (b j) i).symm.trans (b.coord_apply i j))
  simp only [point, map_sum, map_smul, smul_eq_mul, key, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp

lemma coords_point {z : Vec (d+1)} (hz : ∑ j, z j = 1) : coords b (point b z) = z := by
  funext i
  rw [split_coord, coord_point_aux, hz, one_mul, sub_add_cancel]

lemma point_coords (x : E d) : point b (coords b x) = x :=
  b.ext_elem fun j => congrFun (coords_point b (z := coords b x) (b.sum_coord_apply_eq_one x)) j

lemma point_mem {z : Vec (d+1)} (hz : z ∈ Δ (d+1)) : point b z ∈ body b := by
  rw [body, b.convexHull_eq_nonneg_coord]
  change ∀ i, 0 ≤ coords b (point b z) i
  rw [coords_point b hz.2]
  exact hz.1

lemma section_image (a : Vec (d+1)) (ha : 0 ≤ a) (hs : ∑ i, a i ≤ 1) :
    coords b ⁻¹' Ici a ∩ body b =
    (fun x => point b a + (1 - ∑ i, a i) • x) '' body b := by
  let r := 1 - ∑ i, a i
  have hr : 0 ≤ r := sub_nonneg.mpr hs
  have comp (x : E d) (i : Fin (d+1)) :
      coords b (point b a + r • x) i = a i + r * coords b x i := by
    rw [split_coord, map_add, map_smul, smul_eq_mul, coord_point_aux, split_coord b x]
    dsimp [r]
    ring
  ext y
  constructor
  · rintro ⟨hy,_⟩
    change a ≤ coords b y at hy
    rcases hr.eq_or_lt with h0 | hp
    · have hsum : ∑ i, a i = ∑ i, coords b y i := by
        rw [show ∑ i, coords b y i = 1 from b.sum_coord_apply_eq_one y]
        exact (sub_eq_zero.mp h0.symm).symm
      have eq := (Finset.sum_eq_sum_iff_of_le (fun i _ => hy i)).mp hsum
      refine ⟨b 0, subset_convexHull ℝ _ (mem_range_self 0), ?_⟩
      change point b a + r • b 0 = y
      rw [← h0, zero_smul, add_zero, show a = coords b y from funext
        (fun i => eq i (Finset.mem_univ i)), point_coords]
    · let z : Vec (d+1) := fun i => (coords b y i - a i) / r
      have hz : z ∈ Δ (d+1) := by
        refine ⟨fun i => div_nonneg (sub_nonneg.mpr (hy i)) hr, ?_⟩
        dsimp [z]
        rw [← Finset.sum_div, Finset.sum_sub_distrib,
          show ∑ i, coords b y i = 1 from b.sum_coord_apply_eq_one y]
        exact div_self hp.ne'
      refine ⟨point b z, point_mem b hz, b.ext_elem fun i => ?_⟩
      change coords b (point b a + r • point b z) i = coords b y i
      rw [comp, coords_point b hz.2]
      dsimp only [z]
      rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]
  · rintro ⟨x,hx,rfl⟩
    have hy : a ≤ coords b (point b a + r • x) := by
      intro i
      rw [comp]
      exact le_add_of_nonneg_right (mul_nonneg hr ((coords_mem b hx).1 i))
    refine ⟨hy, ?_⟩
    rw [body, b.convexHull_eq_nonneg_coord]
    exact ha.trans hy

lemma scaled_volume (c : E d) (r : ℝ) (hr : 0 ≤ r) (S : Set (E d)) :
    volume ((fun x => c + r • x) '' S) = ENNReal.ofReal (r ^ d) * volume S := by
  rw [← image_image, ← measure_preimage_add volume c,
    preimage_image_eq _ (add_right_injective c), image_smul, Measure.addHaar_smul,
    finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hr _)]

lemma volume_law : Law ((volumeLaw b).map (coords b)) := by
  have hμ := uniformOn_probability (simplex_body b)
  have hc := (cont_coords b).measurable
  refine ⟨Measure.isProbabilityMeasure_map hc.aemeasurable, ?_, ?_⟩
  · apply (ae_map_iff hc.aemeasurable (isCompact_stdSimplex ℝ (Fin (d+1))).measurableSet).mpr
    exact (uniformOn_ae (simplex_body b).1).mono fun _ hx => coords_mem b hx
  · intro a ha hs
    have hnorm : (volume (body b))⁻¹ * volume (body b) = 1 := by
      simpa only [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
        using hμ.measure_univ
    rw [Measure.real, Measure.map_apply hc measurableSet_Ici, volumeLaw, uniformOn,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (simplex_body b).1.measurableSet,
      section_image b a ha hs, scaled_volume _ _ (sub_nonneg.mpr hs), mul_left_comm,
      hnorm, mul_one, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hs) _),
      Nat.add_sub_cancel]

lemma volume_eq {μ : Measure (Vec (d+1))} (h : Law μ) : μ.map (point b) = volumeLaw b := by
  rw [h.ext (volume_law b), Measure.map_map (cont_point b).measurable (cont_coords b).measurable,
    show point b ∘ coords b = id from funext (point_coords b), Measure.map_id]

end SimplexCone
