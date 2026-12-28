import ComplexVolume

/- Normalize a uniform point in the positive part of the l1 unit ball.
For a translated upper orthant the inverse image is a linear image of the
whole cell, including the degenerate case where the sizes sum to one. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {m : ℕ}

def total (m : ℕ) : Vec m →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

lemma total_apply (x : Vec m) : total m x = ∑ i, x i := by
  rw [total, LinearMap.sum_apply]; rfl

def normalizeCell (x : Vec m) : Vec m := fun i => x i / ∑ j, x j

lemma normCell_meas (m : ℕ) : Measurable (normalizeCell (m := m)) := by
  unfold normalizeCell
  apply measurable_pi_lambda
  intro i
  fun_prop

lemma normCell_mem {x : Vec m} (hx : x ∈ cell m) : normalizeCell x ∈ Δ m := by
  refine ⟨fun i => div_nonneg (hx.1 i) hx.2.1.le, ?_⟩
  unfold normalizeCell
  rw [← Finset.sum_div, div_self hx.2.1.ne']

def stretch (a : Vec m) : Vec m →ₗ[ℝ] Vec m :=
  (1 - ∑ i, a i) • LinearMap.id + (total m).smulRight a

lemma stretch_apply (a x : Vec m) (i : Fin m) :
    stretch a x i = (1 - ∑ j, a j) * x i + (∑ j, x j) * a i := by
  simp only [stretch, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, total_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma stretch_sum (a x : Vec m) : ∑ i, stretch a x i = ∑ i, x i := by
  simp only [stretch_apply, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

lemma stretch_det (hm : 2 ≤ m) (a : Vec m) :
    LinearMap.det (stretch a) = (1 - ∑ i, a i)^(m-1) := by
  let r := 1 - ∑ i, a i
  by_cases h : r = 0
  · rw [show 1 - ∑ i, a i = 0 from h, zero_pow (show m-1 ≠ 0 by omega),
      LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hk
    let p : Fin m := ⟨0, by omega⟩
    let q : Fin m := ⟨1, by omega⟩
    have hpq : p ≠ q := by simp [p,q]
    have e : stretch a (Pi.single p 1) = stretch a (Pi.single q 1) := by
      funext i
      simp [stretch_apply, show 1 - ∑ i, a i = 0 from h, Pi.single_apply]
    have hbad := congrFun ((LinearMap.ker_eq_bot.mp hk) e) p
    simp [hpq] at hbad
  · have he : stretch a = r • shear ((-r⁻¹) • a) (total m) := by
      apply LinearMap.ext
      intro x
      funext i
      rw [LinearMap.smul_apply, shear_apply, total_apply, stretch_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      change r * x i + _ = _
      field_simp
      ring
    rw [he, LinearMap.det_smul, shear_det, Module.finrank_pi, Fintype.card_fin, map_smul,
      total_apply, smul_eq_mul]
    change r^m * (1 - -r⁻¹ * ∑ i, a i) = r^(m-1)
    rw [show r^m = r^(m-1)*r by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m by omega)],
      mul_assoc, mul_sub, mul_one, ← mul_assoc r, mul_neg, mul_inv_cancel₀ h]
    dsimp [r]
    ring

lemma stretch_image (a : Vec m) (ha : 0 ≤ a) (hs : ∑ i, a i ≤ 1) :
    normalizeCell ⁻¹' Ici a ∩ cell m = stretch a '' cell m := by
  let r := 1 - ∑ i, a i
  have hr : 0 ≤ r := sub_nonneg.mpr hs
  ext y
  constructor
  · rintro ⟨hy,hc⟩
    have hle (i) : (∑ j, y j) * a i ≤ y i := by
      rw [mul_comm]
      exact (le_div_iff₀ hc.2.1).mp (show a i ≤ y i / ∑ j, y j from hy i)
    rcases hr.eq_or_lt with he|hp
    · have eq : ∑ i, (∑ j, y j) * a i = ∑ i, y i := by
        rw [← Finset.mul_sum, ← sub_eq_zero.mp he.symm, mul_one]
      have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp eq
      refine ⟨y,hc,funext fun i => ?_⟩
      rw [stretch_apply, show 1 - ∑ i, a i = 0 from he.symm, zero_mul, zero_add,
        heq i (Finset.mem_univ i)]
    · let x : Vec m := fun i => (y i - (∑ j, y j) * a i) / r
      have hsum : ∑ i, x i = ∑ i, y i := by
        dsimp [x]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, div_eq_iff hp.ne']
        unfold r
        ring
      refine ⟨x, ⟨fun i => div_nonneg (sub_nonneg.mpr (hle i)) hr, hsum.symm ▸ hc.2⟩, ?_⟩
      funext i
      rw [stretch_apply, hsum]
      change r * ((_ - _) / r) + _ = _
      rw [mul_div_cancel₀ _ hp.ne', sub_add_cancel]
  · rintro ⟨x,hx,rfl⟩
    have pos : 0 < ∑ i, stretch a x i := by rw [stretch_sum]; exact hx.2.1
    have hle (i) : (∑ j, x j) * a i ≤ stretch a x i := by
      rw [stretch_apply]
      exact le_add_of_nonneg_left (mul_nonneg hr (hx.1 i))
    refine ⟨?_, fun i => (mul_nonneg hx.2.1.le (ha i)).trans (hle i), ?_⟩
    · change ∀ i, a i ≤ stretch a x i / ∑ j, stretch a x j
      intro i
      rw [le_div_iff₀ pos, stretch_sum, mul_comm]
      exact hle i
    · rw [stretch_sum]
      exact hx.2

lemma normalized_law (hm : 2 ≤ m) (c : ENNReal)
    (hp : IsProbabilityMeasure (c • volume.restrict (cell m))) :
    Law ((c • volume.restrict (cell m)).map normalizeCell) := by
  have hu : c * volume (cell m) = 1 := by
    simpa only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      using hp.measure_univ
  refine ⟨Measure.isProbabilityMeasure_map (normCell_meas m).aemeasurable, ?_, ?_⟩
  · apply (ae_map_iff (normCell_meas m).aemeasurable (isCompact_stdSimplex ℝ (Fin m)).measurableSet).mpr
    exact ((ae_restrict_mem (μ := (volume : Measure (Vec m))) (cell_meas m)).mono
      fun _ hx => normCell_mem hx).filter_mono (Measure.ae_smul_measure_le c)
  · intro a ha hs
    have hn := pow_nonneg (sub_nonneg.mpr hs) (m-1)
    rw [Measure.real, Measure.map_apply (normCell_meas m) measurableSet_Ici,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (cell_meas m), stretch_image a ha hs,
      Measure.addHaar_image_linearMap, stretch_det hm, abs_of_nonneg hn,
      mul_left_comm, hu, mul_one, ENNReal.toReal_ofReal hn]

end SimplexCone
