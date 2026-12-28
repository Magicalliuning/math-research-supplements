import SimplexLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/- Uniform simplex slicing. The singled-out coordinate has density d (1-s)^(d-1),
and the remaining normalized vector has an independent uniform simplex law. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {d : ℕ}

def dens (d : ℕ) (s : ℝ) : ℝ := d * (1-s)^(d-1)

def beta (d : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun s => ENNReal.ofReal (dens d s))

lemma dens_cont (d : ℕ) : Continuous (dens d) := by unfold dens; fun_prop

lemma dens_nn (d : ℕ) {s : ℝ} (hs : s ≤ 1) : 0 ≤ dens d s :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hs) _)

lemma tail_power (hd : 0 < d) (r a : ℝ) :
    (∫ s in a..r, (d:ℝ) * (r-s)^(d-1)) = (r-a)^d := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(d-1)), integral_pow,
    sub_self, Nat.sub_add_cancel hd, zero_pow hd.ne', sub_zero, Nat.cast_sub hd]
  have hd' : (d:ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_one, sub_add_cancel, mul_div_cancel₀ _ hd']

lemma beta_prob (hd : 0 < d) : IsProbabilityMeasure (beta d) := by
  have hi : IntegrableOn (dens d) (Ioo 0 1) :=
    ((dens_cont d).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] dens d :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => dens_nn d hs.2.le
  constructor
  rw [beta, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp [dens, tail_power hd 1 0]

lemma beta_ae (d : ℕ) : ∀ᵐ s ∂beta d, s ∈ Ioo (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioo).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

lemma beta_integral (d : ℕ) (f : ℝ → ℝ) :
    (∫ s, f s ∂beta d) = ∫ s in (0:ℝ)..1, dens d s * f s := by
  rw [beta, integral_withDensity_eq_integral_toReal_smul
    (dens_cont d).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [ENNReal.toReal_ofReal (dens_nn d hs.2.le), smul_eq_mul]

def insert (j : Fin (d+1)) (s : ℝ) (z : Vec d) : Vec (d+1) :=
  j.insertNth (α := fun _ => ℝ) s (fun i => (1-s) * z i)

lemma insert_same (j : Fin (d+1)) (s : ℝ) (z : Vec d) : insert j s z j = s :=
  Fin.insertNth_apply_same _ _ _

lemma insert_rest (j : Fin (d+1)) (s : ℝ) (z : Vec d) (i : Fin d) :
    insert j s z (j.succAbove i) = (1-s) * z i :=
  Fin.insertNth_apply_succAbove _ _ _ _

lemma insert_cont (j : Fin (d+1)) : Continuous (fun p : ℝ × Vec d => insert j p.1 p.2) := by
  apply continuous_pi
  intro l
  rcases j.eq_self_or_eq_succAbove l with rfl | ⟨i,rfl⟩
  · simp only [insert_same]; exact continuous_fst
  · simp only [insert_rest]; fun_prop

lemma insert_mem (j : Fin (d+1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {z : Vec d}
    (hz : z ∈ Δ d) : insert j s z ∈ Δ (d+1) := by
  constructor
  · rw [Fin.forall_iff_succAbove j]
    exact ⟨by rw [insert_same]; exact hs.1,
      fun i => by rw [insert_rest]; exact mul_nonneg (sub_nonneg.mpr hs.2) (hz.1 i)⟩
  · rw [Fin.sum_univ_succAbove _ j, insert_same]
    simp only [insert_rest, ← Finset.mul_sum, hz.2, mul_one, add_sub_cancel]

lemma prod_real {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsFiniteMeasure ν] {s : Set (X × Y)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := by
  simp only [Measure.real, Measure.prod_apply hs]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable]
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma tail_slice {μ : Measure (Vec d)} (h : Law μ)
    (j : Fin (d+1)) (a : Vec (d+1)) (ha : 0 ≤ a) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    dens d s * μ.real {z | a ≤ insert j s z} =
      (Icc (a j) (1 - ∑ i, a (j.succAbove i))).indicator
        (fun t => (d:ℝ) * (1 - ∑ i, a (j.succAbove i) - t)^(d-1)) s := by
  let v : Vec d := fun i => a (j.succAbove i) / (1-s)
  let B := ∑ i, a (j.succAbove i)
  have hr := sub_pos.mpr hs.2
  have hv : ∑ i, v i = B / (1-s) := (Finset.sum_div _ _ _).symm
  have hlo : 0 ≤ v := fun _ => div_nonneg (ha _) hr.le
  have eq (z : Vec d) : a ≤ insert j s z ↔ a j ≤ s ∧ v ≤ z := by
    change (∀ i, a i ≤ insert j s z i) ↔ _ ∧ ∀ i, v i ≤ z i
    rw [Fin.forall_iff_succAbove j]
    simp only [insert_same, insert_rest, v, div_le_iff₀ hr, mul_comm (1-s)]
  by_cases hl : a j ≤ s
  · have he : {z | a ≤ insert j s z} = Ici v := by
      ext z
      exact (eq z).trans (and_iff_right hl)
    rw [he]
    by_cases hu : s ≤ 1-B
    · have hsum : ∑ i, v i ≤ 1 := by rw [hv, div_le_iff₀ hr]; linarith
      rw [indicator_of_mem (show s ∈ Icc (a j) (1-B) from ⟨hl,hu⟩),
        h.tail v hlo hsum, hv, dens, mul_assoc, ← mul_pow]
      have e : (1-s)*(1-B/(1-s)) = 1-B-s := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']; ring
      rw [e]
    · have hsum : 1 < ∑ i, v i := by rw [hv, lt_div_iff₀ hr]; linarith
      rw [indicator_of_notMem (show s ∉ Icc (a j) (1-B) from fun ht => hu ht.2),
        Measure.real, h.vanish hsum, ENNReal.toReal_zero, mul_zero]
  · have he : {z | a ≤ insert j s z} = ∅ := by
      ext z
      simp [eq z, hl]
    rw [indicator_of_notMem (show s ∉ Icc (a j) (1-B) from fun ht => hl ht.1),
      he, measureReal_empty, mul_zero]

lemma insert_law {μ : Measure (Vec d)} (h : Law μ) (hd : 0 < d) (j : Fin (d+1)) :
    Law (((beta d).prod μ).map (fun p => insert j p.1 p.2)) := by
  have := h.prob
  have := beta_prob hd
  have hm := (insert_cont j).measurable
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · apply (ae_map_iff hm.aemeasurable (isCompact_stdSimplex ℝ (Fin (d+1))).measurableSet).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (beta_ae d),
      Measure.quasiMeasurePreserving_snd.ae h.support] with p hp hq
    exact insert_mem j (Ioo_subset_Icc_self hp) hq
  · intro a ha hs
    let B := ∑ i, a (j.succAbove i)
    have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => ha _
    rw [Fin.sum_univ_succAbove a j] at hs ⊢
    have hsr : a j + B ≤ 1 := hs
    have hu : Icc (a j) (1-B) ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (ha j) (sub_le_self _ hb)
    rw [map_real hm measurableSet_Ici, prod_real (measurableSet_Ici.preimage hm),
      beta_integral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    let g := fun t => (d:ℝ) * (1-B-t)^(d-1)
    refine Eq.trans (b := ∫ s in Ioo (0:ℝ) 1, (Icc (a j) (1-B)).indicator g s)
      (setIntegral_congr_fun measurableSet_Ioo fun s hs' => tail_slice h j a ha s hs') ?_
    rw [← integral_Icc_eq_integral_Ioo, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right hu, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show a j ≤ 1-B by linarith)]
    change (∫ t in a j..1-B, (d:ℝ) * (1-B-t)^(d-1)) = (1-(a j+B))^((d+1)-1)
    rw [tail_power hd, Nat.add_sub_cancel, show 1 - B - a j = 1 - (a j + B) by ring]

end SimplexCone
