import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Body
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Multiplicative Brunn–Minkowski inequality via a self-contained
Prékopa–Leindler theorem for bounded, compactly supported nonnegative
measurable functions on `Fin d → ℝ`.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise ENNReal
namespace Wang.BM

abbrev Space (d : ℕ) := Fin d → ℝ

/-- Elementary 1D Brunn–Minkowski: for bounded nonempty measurable sets `U, V ⊆ ℝ`
and any measurable `W ⊇ U + V`, `volume.real U + volume.real V ≤ volume.real W`. -/
lemma bm_one {U V W : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (_hW : MeasurableSet W) (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hUb : BddAbove U) (hVb : BddBelow V)
    (hUfin : volume U ≠ ⊤) (hVfin : volume V ≠ ⊤) (hWfin : volume W ≠ ⊤)
    (hsub : U + V ⊆ W) :
    volume.real U + volume.real V ≤ volume.real W := by
  let a := sSup U
  let b := sInf V
  have hstep : ∀ ε : ℝ, 0 < ε → volume.real U + volume.real V ≤ volume.real W + 2 * ε := by
    intro ε hε
    obtain ⟨u₀, hu₀, hlt_u⟩ := exists_lt_of_lt_csSup hUne (show a - ε < a by linarith)
    obtain ⟨v₀, hv₀, hlt_v⟩ := exists_lt_of_csInf_lt hVne (show b < b + ε by linarith)
    let U' := (· + v₀) '' U
    let V' := (u₀ + ·) '' V
    have hU'eq : U' = (· - v₀) ⁻¹' U := by ext x; simp [U', sub_eq_add_neg]
    have hV'eq : V' = (· - u₀) ⁻¹' V := by ext x; simp [V', sub_eq_add_neg, add_comm]
    have hU'm : MeasurableSet U' := hU'eq ▸ hU.preimage (measurable_sub_const v₀)
    have hV'm : MeasurableSet V' := hV'eq ▸ hV.preimage (measurable_sub_const u₀)
    have hU'v : volume U' = volume U := by
      rw [hU'eq, (measurePreserving_sub_right volume v₀).measure_preimage hU.nullMeasurableSet]
    have hV'v : volume V' = volume V := by
      rw [hV'eq, (measurePreserving_sub_right volume u₀).measure_preimage hV.nullMeasurableSet]
    have hU'sub : U' ⊆ W := by
      rintro _ ⟨u, hu, rfl⟩; exact hsub (add_mem_add hu hv₀)
    have hV'sub : V' ⊆ W := by
      rintro _ ⟨v, hv, rfl⟩; exact hsub (add_mem_add hu₀ hv)
    have hIsub : U' ∩ V' ⊆ Ioo (a + b - ε) (a + b + ε) := by
      rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq⟩⟩
      have hu_le : u ≤ a := le_csSup hUb hu
      have hv_ge : b ≤ v := csInf_le hVb hv
      constructor <;> linarith
    have hI : volume.real (U' ∩ V') ≤ 2 * ε := by
      calc volume.real (U' ∩ V')
          ≤ volume.real (Ioo (a + b - ε) (a + b + ε)) :=
            measureReal_mono hIsub (by simp [Real.volume_Ioo])
        _ = 2 * ε := by
            rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
            ring
    have hUn : volume.real (U' ∪ V') ≤ volume.real W :=
      measureReal_mono (union_subset hU'sub hV'sub) hWfin
    have hadd := measureReal_union_add_inter (μ := volume) hV'm
      (hU'v.trans_ne hUfin) (hV'v.trans_ne hVfin)
    have hU'r : volume.real U' = volume.real U := congrArg ENNReal.toReal hU'v
    have hV'r : volume.real V' = volume.real V := congrArg ENNReal.toReal hV'v
    linarith
  by_contra! hbad
  have := hstep ((volume.real U + volume.real V - volume.real W) / 4) (by linarith)
  linarith

/-- Box support predicate: vanishes outside `[-R, R]^d`. -/
def BoxSupp {d : ℕ} (R : ℝ) (f : Space d → ℝ) : Prop :=
  ∀ x, (∃ i, R < |x i|) → f x = 0

lemma boxSupp_integrable {d : ℕ} {R M : ℝ} {f : Space d → ℝ}
    (hm : Measurable f) (hnn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ M)
    (hs : BoxSupp R f) : Integrable f volume := by
  let B : Set (Space d) := Set.univ.pi fun _ : Fin d => Icc (-R) R
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hind : Integrable (B.indicator fun _ => M) volume :=
    (integrableOn_const hB.measure_lt_top.ne).integrable_indicator hB.measurableSet
  refine hind.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
  by_cases hx : x ∈ B
  · simp [Set.indicator_of_mem hx, hb x]
  · simp only [B, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    have hgt : R < |x i| := by
      rcases hi with h | h
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl h)
    rw [hs x ⟨i, hgt⟩, Set.indicator_of_notMem (by
      simp only [B, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le]
      exact ⟨i, hi⟩)]

lemma layercake_real_eq {R : ℝ} (_hR : 0 ≤ R) {f : ℝ → ℝ}
    (hm : Measurable f) (hnn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (hs : ∀ x, R < |x| → f x = 0) :
    ∫ t in Ioo (0:ℝ) 1, volume.real {x : ℝ | t < f x} = ∫ x : ℝ, f x := by
  have hint : Integrable f volume := by
    have hB : IsCompact (Icc (-R) R) := isCompact_Icc
    refine ((integrableOn_const (C := (1:ℝ)) hB.measure_lt_top.ne).integrable_indicator
      hB.measurableSet).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    by_cases hx : x ∈ Icc (-R) R
    · simp [Set.indicator_of_mem hx, hb x]
    · have hgt : R < |x| := by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h)
      rw [hs x hgt, Set.indicator_of_notMem hx]
  have hlc := lintegral_eq_lintegral_meas_lt (μ := volume)
    (Eventually.of_forall hnn) hm.aemeasurable
  have hsub : ∫⁻ t in Ioi (0:ℝ), volume {x : ℝ | t < f x} =
      ∫⁻ t in Ioo (0:ℝ) 1, volume {x : ℝ | t < f x} := by
    have hcongr : ∫⁻ t in Ioi (0:ℝ), volume {x : ℝ | t < f x} =
        ∫⁻ t in Ioi (0:ℝ), (Ioo (0:ℝ) 1).indicator (fun t => volume {x : ℝ | t < f x}) t := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      by_cases h1 : t < 1
      · simp [Set.indicator_of_mem (show t ∈ Ioo (0:ℝ) 1 from ⟨ht, h1⟩)]
      · simp only [Set.indicator_of_notMem (show t ∉ Ioo (0:ℝ) 1 from fun h => h1 h.2)]
        have hempty : {x : ℝ | t < f x} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hb x).trans (le_of_not_gt h1)
        simp [hempty]
    rw [hcongr, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
  have hl : (∫⁻ x : ℝ, ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ x : ℝ, f x) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)).symm
  rw [hlc, hsub] at hl
  have hfin (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : volume {x : ℝ | t < f x} ≤ volume (Icc (-R) R) := by
    refine measure_mono fun x hx => ?_
    by_contra hnot
    have hgt : R < |x| := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl h)
    have : t < 0 := by simpa [hs x hgt] using hx
    linarith [ht.1]
  have hRfin : volume (Icc (-R) R) < ⊤ := isCompact_Icc.measure_lt_top
  have hm_slice : Measurable (fun t : ℝ => volume {x : ℝ | t < f x}) :=
    measurable_measure_prodMk_left (s := {p : ℝ × ℝ | p.1 < f p.2})
      (measurableSet_lt measurable_fst (hm.comp measurable_snd))
  have hint_slice : IntegrableOn (fun t : ℝ => volume.real {x : ℝ | t < f x}) (Ioo (0:ℝ) 1) := by
    refine (integrableOn_const (C := volume.real (Icc (-R) R))
      (by simp [Real.volume_Ioo])).mono' hm_slice.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono hRfin.ne (hfin t ht)
  have hr : ∫⁻ t in Ioo (0:ℝ) 1, volume {x : ℝ | t < f x} =
      ENNReal.ofReal (∫ t in Ioo (0:ℝ) 1, volume.real {x : ℝ | t < f x}) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_slice (Eventually.of_forall fun _ => measureReal_nonneg)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    exact (ENNReal.ofReal_toReal ((hfin t ht).trans_lt hRfin).ne).symm
  rw [hr] at hl
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioo fun _ _ => measureReal_nonneg)
    (integral_nonneg hnn)).mp hl

lemma layercake_real_le {R M : ℝ} {h : ℝ → ℝ}
    (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x) (hb : ∀ x, h x ≤ M)
    (hs : ∀ x, R < |x| → h x = 0) :
    ∫ t in Ioo (0:ℝ) 1, volume.real {x : ℝ | t < h x} ≤ ∫ x : ℝ, h x := by
  have hB : IsCompact (Icc (-R) R) := isCompact_Icc
  have hint : Integrable h volume := by
    refine ((integrableOn_const (C := M) hB.measure_lt_top.ne).integrable_indicator
      hB.measurableSet).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    by_cases hx : x ∈ Icc (-R) R
    · simp [Set.indicator_of_mem hx, hb x]
    · have hgt : R < |x| := by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h' | h'
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h')
      rw [hs x hgt, Set.indicator_of_notMem hx]
  have hlc := lintegral_eq_lintegral_meas_lt (μ := volume)
    (Eventually.of_forall hnn) hm.aemeasurable
  have hle : ∫⁻ t in Ioo (0:ℝ) 1, volume {x : ℝ | t < h x} ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (h x) := by
    rw [hlc]
    exact lintegral_mono_set Ioo_subset_Ioi_self
  have hfin (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : volume {x : ℝ | t < h x} ≤ volume (Icc (-R) R) := by
    refine measure_mono fun x hx => ?_
    by_contra hnot
    have hgt : R < |x| := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h' | h'
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl h')
    have : t < 0 := by simpa [hs x hgt] using hx
    linarith [ht.1]
  have hRfin : volume (Icc (-R) R) < ⊤ := hB.measure_lt_top
  have hm_slice : Measurable (fun t : ℝ => volume {x : ℝ | t < h x}) :=
    measurable_measure_prodMk_left (s := {p : ℝ × ℝ | p.1 < h p.2})
      (measurableSet_lt measurable_fst (hm.comp measurable_snd))
  have hint_slice : IntegrableOn (fun t : ℝ => volume.real {x : ℝ | t < h x}) (Ioo (0:ℝ) 1) := by
    refine (integrableOn_const (C := volume.real (Icc (-R) R))
      (by simp [Real.volume_Ioo])).mono' hm_slice.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono hRfin.ne (hfin t ht)
  have hr : ∫⁻ t in Ioo (0:ℝ) 1, volume {x : ℝ | t < h x} =
      ENNReal.ofReal (∫ t in Ioo (0:ℝ) 1, volume.real {x : ℝ | t < h x}) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_slice (Eventually.of_forall fun _ => measureReal_nonneg)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    exact (ENNReal.ofReal_toReal ((hfin t ht).trans_lt hRfin).ne).symm
  rw [hr, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn)).mp hle

/-- 1D Prékopa–Leindler inequality for bounded, compactly supported nonnegative
measurable functions. -/
theorem prekopa_leindler_one {R Mf Mg Mh lam : ℝ} (hR : 0 ≤ R)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : ℝ → ℝ}
    (hmf : Measurable f) (hmg : Measurable g) (hmh : Measurable h)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ y, 0 ≤ g y) (hnh : ∀ z, 0 ≤ h z)
    (hbf : ∀ x, f x ≤ Mf) (hbg : ∀ y, g y ≤ Mg) (hbh : ∀ z, h z ≤ Mh)
    (hsf : ∀ x, R < |x| → f x = 0) (hsg : ∀ y, R < |y| → g y = 0)
    (hsh : ∀ z, R < |z| → h z = 0)
    (hineq : ∀ x y, f x ^ (1 - lam) * g y ^ lam ≤ h ((1 - lam) * x + lam * y)) :
    (∫ x, f x) ^ (1 - lam) * (∫ y, g y) ^ lam ≤ ∫ z, h z := by
  have h1l : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases hfz : ∀ x, f x = 0
  · have : ∫ x, f x = 0 := by simp [hfz]
    rw [this, Real.zero_rpow h1l.ne', zero_mul]
    exact integral_nonneg hnh
  by_cases hgz : ∀ y, g y = 0
  · have : ∫ y, g y = 0 := by simp [hgz]
    rw [this, Real.zero_rpow hlam0.ne', mul_zero]
    exact integral_nonneg hnh
  push Not at hfz hgz
  obtain ⟨x₀, hx₀⟩ := hfz
  obtain ⟨y₀, hy₀⟩ := hgz
  let af := sSup (range f)
  let ag := sSup (range g)
  have hBddF : BddAbove (range f) := ⟨Mf, by rintro _ ⟨x, rfl⟩; exact hbf x⟩
  have hBddG : BddAbove (range g) := ⟨Mg, by rintro _ ⟨y, rfl⟩; exact hbg y⟩
  have haf : 0 < af := lt_of_lt_of_le (lt_of_le_of_ne (hnf x₀) hx₀.symm)
    (le_csSup hBddF (mem_range_self x₀))
  have hag : 0 < ag := lt_of_lt_of_le (lt_of_le_of_ne (hng y₀) hy₀.symm)
    (le_csSup hBddG (mem_range_self y₀))
  let C := af ^ (1 - lam) * ag ^ lam
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos haf _) (Real.rpow_pos_of_pos hag _)
  let f₁ := fun x => f x / af
  let g₁ := fun y => g y / ag
  let h₁ := fun z => h z / C
  have hf₁_le (x : ℝ) : f₁ x ≤ 1 := (div_le_one haf).mpr (le_csSup hBddF (mem_range_self x))
  have hg₁_le (y : ℝ) : g₁ y ≤ 1 := (div_le_one hag).mpr (le_csSup hBddG (mem_range_self y))
  have hRfin : volume (Icc (-R) R) < ⊤ := isCompact_Icc.measure_lt_top
  have hsub_box {q : ℝ → ℝ} (hsq : ∀ x, R < |x| → q x = 0) {t : ℝ} (ht : 0 < t) :
      {x : ℝ | t < q x} ⊆ Icc (-R) R := by
    intro x hx
    by_contra hnot
    have hgt : R < |x| := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h' | h'
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl h')
    have : t < 0 := by simpa [hsq x hgt] using hx
    linarith
  have hslice (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (1 - lam) * volume.real {x : ℝ | t < f₁ x} + lam * volume.real {y : ℝ | t < g₁ y} ≤
        volume.real {z : ℝ | t < h₁ z} := by
    let U := {x : ℝ | t < f₁ x}
    let V := {y : ℝ | t < g₁ y}
    let W := {z : ℝ | t < h₁ z}
    have hUm : MeasurableSet U := measurableSet_lt measurable_const (hmf.div_const af)
    have hVm : MeasurableSet V := measurableSet_lt measurable_const (hmg.div_const ag)
    have hWm : MeasurableSet W := measurableSet_lt measurable_const (hmh.div_const C)
    have hUsub : U ⊆ Icc (-R) R := hsub_box (fun x hx => by simp [f₁, hsf x hx]) ht.1
    have hVsub : V ⊆ Icc (-R) R := hsub_box (fun y hy => by simp [g₁, hsg y hy]) ht.1
    have hWsub : W ⊆ Icc (-R) R := hsub_box (fun z hz => by simp [h₁, hsh z hz]) ht.1
    obtain ⟨_, ⟨ux, rfl⟩, hux⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (show t * af < af by nlinarith [ht.2])
    obtain ⟨_, ⟨vy, rfl⟩, hvy⟩ := exists_lt_of_lt_csSup (range_nonempty g)
      (show t * ag < ag by nlinarith [ht.2])
    have hUne : U.Nonempty := ⟨ux, (lt_div_iff₀ haf).mpr hux⟩
    have hVne : V.Nonempty := ⟨vy, (lt_div_iff₀ hag).mpr hvy⟩
    have hU'eq : (1 - lam) • U = ((1 - lam)⁻¹ * ·) ⁻¹' U := by
      ext x; simp [mem_smul_set_iff_inv_smul_mem₀ h1l.ne']
    have hV'eq : lam • V = (lam⁻¹ * ·) ⁻¹' V := by
      ext x; simp [mem_smul_set_iff_inv_smul_mem₀ hlam0.ne']
    have hU'm : MeasurableSet ((1 - lam) • U) :=
      hU'eq ▸ hUm.preimage (measurable_const_mul (1 - lam)⁻¹)
    have hV'm : MeasurableSet (lam • V) :=
      hV'eq ▸ hVm.preimage (measurable_const_mul lam⁻¹)
    have hU'sub : (1 - lam) • U ⊆ Icc (-(1 - lam) * R) ((1 - lam) * R) := by
      rintro _ ⟨x, hx, rfl⟩; have := hUsub hx; change (1 - lam) * x ∈ _; constructor <;> nlinarith [this.1, this.2]
    have hV'sub : lam • V ⊆ Icc (-(lam * R)) (lam * R) := by
      rintro _ ⟨y, hy, rfl⟩; have := hVsub hy; change lam * y ∈ _; constructor <;> nlinarith [this.1, this.2]
    have hsum : (1 - lam) • U + lam • V ⊆ W := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have hfx : t < f x / af := hx
      have hgy : t < g y / ag := hy
      have h1 : t ^ (1 - lam) < (f x / af) ^ (1 - lam) :=
        Real.rpow_lt_rpow ht.1.le hfx h1l
      have h2 : t ^ lam < (g y / ag) ^ lam :=
        Real.rpow_lt_rpow ht.1.le hgy hlam0
      have h3 : t < (f x / af) ^ (1 - lam) * (g y / ag) ^ lam := by
        calc t = t ^ ((1 - lam) + lam) := by simp
          _ = t ^ (1 - lam) * t ^ lam := Real.rpow_add ht.1 _ _
          _ < (f x / af) ^ (1 - lam) * (g y / ag) ^ lam :=
              mul_lt_mul h1 h2.le (Real.rpow_pos_of_pos ht.1 lam)
                (Real.rpow_nonneg (div_nonneg (hnf x) haf.le) _)
      change t < h ((1 - lam) * x + lam * y) / C
      rw [lt_div_iff₀ hC]
      have hrew : (f x / af) ^ (1 - lam) * (g y / ag) ^ lam * C =
          f x ^ (1 - lam) * g y ^ lam := by
        rw [Real.div_rpow (hnf x) haf.le, Real.div_rpow (hng y) hag.le]
        dsimp only [C]
        field_simp [(Real.rpow_pos_of_pos haf _).ne', (Real.rpow_pos_of_pos hag _).ne']
      exact (mul_lt_mul_of_pos_right h3 hC).trans_le (hrew.le.trans (hineq x y))
    have hU'fin : volume ((1 - lam) • U) ≠ ⊤ :=
      ((measure_mono hU'sub).trans_lt isCompact_Icc.measure_lt_top).ne
    have hV'fin : volume (lam • V) ≠ ⊤ :=
      ((measure_mono hV'sub).trans_lt isCompact_Icc.measure_lt_top).ne
    have hWfin : volume W ≠ ⊤ :=
      ((measure_mono hWsub).trans_lt hRfin).ne
    have hbm := bm_one hU'm hV'm hWm (hUne.smul_set) (hVne.smul_set)
      ⟨(1 - lam) * R, fun _ h => (hU'sub h).2⟩
      ⟨-(lam * R), fun _ h => (hV'sub h).1⟩
      hU'fin hV'fin hWfin hsum
    have hvolU : volume.real ((1 - lam) • U) = (1 - lam) * volume.real U := by
      rw [Measure.real, Measure.addHaar_smul_of_nonneg volume h1l.le,
        Module.finrank_self, pow_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1l.le]; rfl
    have hvolV : volume.real (lam • V) = lam * volume.real V := by
      rw [Measure.real, Measure.addHaar_smul_of_nonneg volume hlam0.le,
        Module.finrank_self, pow_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam0.le]; rfl
    rwa [hvolU, hvolV] at hbm
  have hint_sl {q : ℝ → ℝ} (hmq : Measurable q) (hsq : ∀ x, R < |x| → q x = 0) :
      IntegrableOn (fun t : ℝ => volume.real {x : ℝ | t < q x}) (Ioo (0:ℝ) 1) := by
    have hm_slice : Measurable (fun t : ℝ => volume {x : ℝ | t < q x}) :=
      measurable_measure_prodMk_left (s := {p : ℝ × ℝ | p.1 < q p.2})
        (measurableSet_lt measurable_fst (hmq.comp measurable_snd))
    refine (integrableOn_const (C := volume.real (Icc (-R) R))
      (by simp [Real.volume_Ioo])).mono' hm_slice.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono hRfin.ne (measure_mono (hsub_box hsq ht.1))
  have hIf := hint_sl (hmf.div_const af) (fun x hx => by simp [hsf x hx])
  have hIg := hint_sl (hmg.div_const ag) (fun y hy => by simp [hsg y hy])
  have hIh := hint_sl (hmh.div_const C) (fun z hz => by simp [hsh z hz])
  have hmono := setIntegral_mono_on ((hIf.const_mul (1 - lam)).add (hIg.const_mul lam))
    hIh measurableSet_Ioo hslice
  change ∫ t in Ioo (0:ℝ) 1, ((1 - lam) * volume.real {x : ℝ | t < f₁ x} +
      lam * volume.real {y : ℝ | t < g₁ y}) ≤ ∫ t in Ioo (0:ℝ) 1, volume.real {z : ℝ | t < h₁ z} at hmono
  rw [integral_add (hIf.const_mul (1 - lam)) (hIg.const_mul lam),
    integral_const_mul, integral_const_mul] at hmono
  rw [layercake_real_eq hR (hmf.div_const af) (fun x => div_nonneg (hnf x) haf.le)
        hf₁_le (fun x hx => by simp [hsf x hx]),
      layercake_real_eq hR (hmg.div_const ag) (fun y => div_nonneg (hng y) hag.le)
        hg₁_le (fun y hy => by simp [hsg y hy])] at hmono
  have hle_h := layercake_real_le (R := R) (M := Mh / C) (hmh.div_const C)
    (fun z => div_nonneg (hnh z) hC.le) (fun z => div_le_div_of_nonneg_right (hbh z) hC.le)
    (fun z hz => by simp [hsh z hz])
  have hlin : ((1 - lam) * ∫ x, f₁ x) + (lam * ∫ y, g₁ y) ≤ ∫ z, h₁ z := hmono.trans hle_h
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (p₁ := ∫ x, f₁ x) (p₂ := ∫ y, g₁ y) h1l.le hlam0.le
    (integral_nonneg fun x => div_nonneg (hnf x) haf.le)
    (integral_nonneg fun y => div_nonneg (hng y) hag.le) (by ring)
  have hres : (∫ x, f₁ x) ^ (1 - lam) * (∫ y, g₁ y) ^ lam ≤ ∫ z, h₁ z := hgm.trans hlin
  have hf_int : ∫ x, f₁ x = (∫ x, f x) / af := integral_div af f
  have hg_int : ∫ y, g₁ y = (∫ y, g y) / ag := integral_div ag g
  have hh_int : ∫ z, h₁ z = (∫ z, h z) / C := integral_div C h
  rw [hf_int, hg_int, hh_int, Real.div_rpow (integral_nonneg hnf) haf.le,
    Real.div_rpow (integral_nonneg hng) hag.le, le_div_iff₀ hC] at hres
  have hrew : (∫ x, f x) ^ (1 - lam) / af ^ (1 - lam) *
      ((∫ y, g y) ^ lam / ag ^ lam) * C =
      (∫ x, f x) ^ (1 - lam) * (∫ y, g y) ^ lam := by
    dsimp only [C]
    field_simp [(Real.rpow_pos_of_pos haf _).ne', (Real.rpow_pos_of_pos hag _).ne']
  rwa [hrew] at hres

/-- Prékopa–Leindler inequality in every dimension `d` for bounded,
box-supported nonnegative measurable functions. -/
theorem prekopa_leindler {d : ℕ} {R lam : ℝ} (hR : 0 ≤ R)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ {Mf Mg Mh : ℝ} {f g h : Space d → ℝ},
    Measurable f → Measurable g → Measurable h →
    (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → (∀ z, 0 ≤ h z) →
    (∀ x, f x ≤ Mf) → (∀ y, g y ≤ Mg) → (∀ z, h z ≤ Mh) →
    BoxSupp R f → BoxSupp R g → BoxSupp R h →
    (∀ x y, f x ^ (1 - lam) * g y ^ lam ≤ h ((1 - lam) • x + lam • y)) →
    (∫ x, f x) ^ (1 - lam) * (∫ y, g y) ^ lam ≤ ∫ z, h z := by
  induction d with
  | zero =>
    intro Mf Mg Mh f g h _ _ _ _ _ _ _ _ _ _ _ _ hineq
    have h0 (q : Space 0 → ℝ) : ∫ x : Space 0, q x = q 0 := by
      have hc : (fun x : Space 0 => q x) = fun _ => q 0 := funext fun x => congrArg q (Subsingleton.elim x 0)
      rw [hc, integral_const, smul_eq_mul, Measure.real,
        show (volume : Measure (Space 0)) Set.univ = 1 by
          change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
          rw [Measure.pi_univ]; simp]
      simp
    rw [h0, h0, h0]
    simpa [Subsingleton.elim ((1 - lam) • (0 : Space 0) + lam • (0 : Space 0)) 0] using hineq 0 0
  | succ d ih =>
    intro Mf Mg Mh f g h hmf hmg hmh hnf hng hnh hbf hbg hbh hsf hsg hsh hineq
    have h1l : 0 < 1 - lam := sub_pos.mpr hlam1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let F (s : ℝ) : ℝ := ∫ u : Space d, f (e.symm (s, u))
    let G (t : ℝ) : ℝ := ∫ v : Space d, g (e.symm (t, v))
    let H (r : ℝ) : ℝ := ∫ w : Space d, h (e.symm (r, w))
    have hmeas_sl {q : Space (d + 1) → ℝ} (hmq : Measurable q) :
        Measurable (fun s : ℝ => ∫ u : Space d, q (e.symm (s, u))) :=
      (show StronglyMeasurable (Function.uncurry fun (s : ℝ) (u : Space d) => q (e.symm (s, u))) from
        (hmq.comp e.symm.measurable).stronglyMeasurable).integral_prod_right.measurable
    have hbd_sl {q : Space (d + 1) → ℝ} {M : ℝ} (hmq : Measurable q) (hnq : ∀ x, 0 ≤ q x)
        (hbq : ∀ x, q x ≤ M) (hsq : BoxSupp R q) (s : ℝ) :
        (∫ u : Space d, q (e.symm (s, u))) ≤ M * (2 * R) ^ d := by
      let B : Set (Space d) := Set.univ.pi fun _ : Fin d => Icc (-R) R
      have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
      have hBvol : volume.real B = (2 * R) ^ d := by
        rw [Measure.real,
          show (volume : Measure (Space d)) B =
            (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi fun _ => Icc (-R) R) from rfl,
          Measure.pi_pi]
        simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by linarith), ENNReal.toReal_ofReal (by positivity)]
      have hqi : Integrable (fun u : Space d => q (e.symm (s, u))) volume :=
        boxSupp_integrable (R := R) ((hmq.comp e.symm.measurable).comp (measurable_const.prodMk measurable_id))
          (fun u => hnq _) (fun u => hbq _) (fun u ⟨i, hi⟩ => hsq (e.symm (s, u)) ⟨i.succ, by simpa [e] using hi⟩)
      have hle : ∫ u : Space d, q (e.symm (s, u)) ≤ ∫ u : Space d, B.indicator (fun _ => M) u := by
        refine integral_mono hqi ((integrableOn_const hB.measure_lt_top.ne).integrable_indicator hB.measurableSet) ?_
        intro u; dsimp only
        by_cases hu : u ∈ B
        · simp [Set.indicator_of_mem hu, hbq _]
        · simp only [B, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le] at hu
          obtain ⟨i, hi⟩ := hu
          have hgt : R < |u i| := by
            rcases hi with h' | h'
            · exact lt_abs.mpr (Or.inr (by linarith))
            · exact lt_abs.mpr (Or.inl h')
          have hz : q (e.symm (s, u)) = 0 := hsq (e.symm (s, u)) ⟨i.succ, by simpa [e] using hgt⟩
          rw [hz, Set.indicator_of_notMem (by
            simp only [B, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le]; exact ⟨i, hi⟩)]
      refine hle.trans_eq ?_
      rw [integral_indicator hB.measurableSet, setIntegral_const, smul_eq_mul, hBvol, mul_comm]
    have hsupp_sl {q : Space (d + 1) → ℝ} (hsq : BoxSupp R q) (s : ℝ) (hs : R < |s|) :
        ∫ u : Space d, q (e.symm (s, u)) = 0 := by
      have : ∀ u : Space d, q (e.symm (s, u)) = 0 :=
        fun u => hsq _ ⟨0, by simpa [e] using hs⟩
      simp [this]
    have hFGH (s t : ℝ) : F s ^ (1 - lam) * G t ^ lam ≤ H ((1 - lam) * s + lam * t) := by
      refine ih (Mf := Mf) (Mg := Mg) (Mh := Mh)
        ((hmf.comp e.symm.measurable).comp (measurable_const.prodMk measurable_id))
        ((hmg.comp e.symm.measurable).comp (measurable_const.prodMk measurable_id))
        ((hmh.comp e.symm.measurable).comp (measurable_const.prodMk measurable_id))
        (fun u => hnf _) (fun v => hng _) (fun w => hnh _)
        (fun u => hbf _) (fun v => hbg _) (fun w => hbh _)
        (fun u ⟨i, hi⟩ => hsf _ ⟨i.succ, by simpa [e] using hi⟩)
        (fun v ⟨i, hi⟩ => hsg _ ⟨i.succ, by simpa [e] using hi⟩)
        (fun w ⟨i, hi⟩ => hsh _ ⟨i.succ, by simpa [e] using hi⟩)
        fun u v => ?_
      have heq : e.symm ((1 - lam) * s + lam * t, (1 - lam) • u + lam • v) =
          (1 - lam) • e.symm (s, u) + lam • e.symm (t, v) := by
        funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [e]
      rw [heq]; exact hineq _ _
    have h1d := prekopa_leindler_one hR hlam0 hlam1
      (hmeas_sl hmf) (hmeas_sl hmg) (hmeas_sl hmh)
      (fun s => integral_nonneg fun u => hnf _)
      (fun t => integral_nonneg fun v => hng _)
      (fun r => integral_nonneg fun w => hnh _)
      (hbd_sl hmf hnf hbf hsf) (hbd_sl hmg hng hbg hsg) (hbd_sl hmh hnh hbh hsh)
      (hsupp_sl hsf) (hsupp_sl hsg) (hsupp_sl hsh) hFGH
    have hfub {q : Space (d + 1) → ℝ} {M : ℝ} (hmq : Measurable q)
        (hnq : ∀ x, 0 ≤ q x) (hbq : ∀ x, q x ≤ M) (hsq : BoxSupp R q) :
        ∫ s : ℝ, (∫ u : Space d, q (e.symm (s, u))) = ∫ x : Space (d + 1), q x := by
      have hi : Integrable q volume := boxSupp_integrable hmq hnq hbq hsq
      have hip : Integrable (fun p : ℝ × Space d => q (e.symm p)) (volume.prod volume) :=
        (hmp.symm.integrable_comp_of_integrable hi)
      rw [← integral_prod _ hip, ← hmp.symm.integral_comp']
    rwa [hfub hmf hnf hbf hsf, hfub hmg hng hbg hsg, hfub hmh hnh hbh hsh] at h1d

/-- Multiplicative Brunn–Minkowski inequality for compact subsets of `Fin d → ℝ`. -/
theorem mult_bm_pi {d : ℕ} {A B C : Set (Space d)}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsub : (1 - lam) • A + lam • B ⊆ C) :
    volume.real A ^ (1 - lam) * volume.real B ^ lam ≤ volume.real C := by
  have h1l : 0 < 1 - lam := sub_pos.mpr hlam1
  obtain ⟨RA, hRA⟩ := hA.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨RB, hRB⟩ := hB.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨RC, hRC⟩ := hC.isBounded.subset_closedBall (0 : Space d)
  let R := max 0 (max RA (max RB RC))
  have hR : 0 ≤ R := le_max_left _ _
  have hsupp_ind {S : Set (Space d)} {RS : ℝ} (hRS : S ⊆ Metric.closedBall 0 RS)
      (hle : RS ≤ R) : BoxSupp R (S.indicator fun _ => (1 : ℝ)) := by
    intro x ⟨i, hi⟩
    refine Set.indicator_of_notMem (fun hx => ?_) _
    have hn : ‖x‖ ≤ RS := by simpa [Metric.mem_closedBall, dist_zero_right] using hRS hx
    have hci : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    linarith
  have hind_int {S : Set (Space d)} (hS : IsCompact S) :
      ∫ x : Space d, S.indicator (fun _ => (1 : ℝ)) x = volume.real S := by
    rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have hres := prekopa_leindler (d := d) hR hlam0 hlam1
    (Mf := 1) (Mg := 1) (Mh := 1)
    (measurable_const.indicator hA.measurableSet)
    (measurable_const.indicator hB.measurableSet)
    (measurable_const.indicator hC.measurableSet)
    (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y)
    (fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z)
    (fun x => by by_cases hx : x ∈ A <;> simp [hx])
    (fun y => by by_cases hy : y ∈ B <;> simp [hy])
    (fun z => by by_cases hz : z ∈ C <;> simp [hz])
    (hsupp_ind hRA ((le_max_left _ _).trans (le_max_right _ _)))
    (hsupp_ind hRB (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    (hsupp_ind hRC (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    fun x y => by
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · have hz : (1 - lam) • x + lam • y ∈ C :=
            hsub (add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))
          simp [hx, hy, hz]
        · simp [hx, hy, Real.zero_rpow hlam0.ne',
            Set.indicator_nonneg (fun _ _ => zero_le_one)]
      · simp [hx, Real.zero_rpow h1l.ne',
          Set.indicator_nonneg (fun _ _ => zero_le_one)]
  rwa [hind_int hA, hind_int hB, hind_int hC] at hres

/-- Euclidean multiplicative Brunn–Minkowski inequality. -/
theorem mult_bm {d : ℕ} {A B C : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsub : (1 - lam) • A + lam • B ⊆ C) :
    volume.real A ^ (1 - lam) * volume.real B ^ lam ≤ volume.real C := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Space d := PiLp.continuousLinearEquiv 2 ℝ _
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hvol (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsCompact S) :
      volume.real (e '' S) = volume.real S := by
    rw [Measure.real, Measure.real,
      ← hmp.measure_preimage (hS.image e.continuous).measurableSet.nullMeasurableSet,
      preimage_image_eq S e.injective]
  have hsub' : (1 - lam) • (e '' A) + lam • (e '' B) ⊆ e '' C := by
    rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(1 - lam) • a + lam • b,
      hsub (add_mem_add (smul_mem_smul_set ha) (smul_mem_smul_set hb)), ?_⟩
    rw [map_add, map_smul, map_smul]
  have hres := mult_bm_pi (hA.image e.continuous) (hB.image e.continuous) (hC.image e.continuous)
    hlam0 hlam1 hsub'
  rwa [hvol A hA, hvol B hB, hvol C hC] at hres

end Wang.BM
