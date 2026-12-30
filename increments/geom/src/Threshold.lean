import ReflectionColor

/-! Round a nonnegative cost to one open independent set for all edges
using opposite thresholds on the two colours. -/

noncomputable section
open MeasureTheory Set Filter
namespace Wang

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
  {m r : ℝ} {f g : X → ℝ}

def selected (f g : X → ℝ) (m t : ℝ) : Set X :=
  {x | 0 < f x ∧ g x < t} ∪ {x | f x < 0 ∧ g x < m-t}

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma selected_open (hf : Continuous f) (hg : Continuous g) (m t : ℝ) :
    IsOpen (selected f g m t) :=
  ((isOpen_lt continuous_const hf).inter (isOpen_lt hg continuous_const)).union
    ((isOpen_lt hf continuous_const).inter (isOpen_lt hg continuous_const))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MetricSpace X] in
lemma selected_pair {x y : X} {t : ℝ} (hx : x ∈ selected f g m t)
    (hy : y ∈ selected f g m t) (he : f y = -f x) : g x + g y < m := by
  rcases hx with ⟨hx,hx'⟩|⟨hx,hx'⟩ <;>
    rcases hy with ⟨hy,hy'⟩|⟨hy,hy'⟩ <;> linarith

def thresholdSet (f g : X → ℝ) (m : ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ selected f g m p.2}

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma threshold_open (hf : Continuous f) (hg : Continuous g) (m : ℝ) :
    IsOpen (thresholdSet f g m) :=
  ((isOpen_lt continuous_const (hf.comp continuous_fst)).inter
    (isOpen_lt (hg.comp continuous_fst) continuous_snd)).union
  ((isOpen_lt (hf.comp continuous_fst) continuous_const).inter
    (isOpen_lt (hg.comp continuous_fst) (continuous_const.sub continuous_snd)))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MetricSpace X] in
lemma threshold_length {x : X} (hf : f x ≠ 0) (hg : 0 ≤ g x) (m : ℝ) :
    m - g x ≤ ∫ t in Ioo (0:ℝ) m,
      (thresholdSet f g m).indicator (1 : X × ℝ → ℝ) (x,t) := by
  classical
  rcases hf.lt_or_gt with hn|hp
  · have he : (fun t => (thresholdSet f g m).indicator (1 : X × ℝ → ℝ) (x,t)) =
        (Iio (m-g x)).indicator (1 : ℝ → ℝ) := by
      funext t
      have hi : (x,t) ∈ thresholdSet f g m ↔ t < m - g x := by
        change ((0 < f x ∧ g x < t) ∨ (f x < 0 ∧ g x < m - t)) ↔ _
        simp only [hn,not_lt.mpr hn.le,false_and,false_or,true_and]
        constructor <;> intro <;> linarith
      simp only [indicator_apply,hi,mem_Iio,Pi.one_apply]
    have hs : Ioo 0 m ∩ Iio (m-g x) = Ioo 0 (m-g x) := by
      ext t
      simp only [mem_inter_iff,mem_Ioo,mem_Iio]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le (sub_le_self _ hg)⟩,h.2⟩⟩
    rw [show (∫ t in Ioo (0:ℝ) m, (thresholdSet f g m).indicator (1 : X × ℝ → ℝ) (x,t)) =
      ∫ t in Ioo (0:ℝ) m, (Iio (m-g x)).indicator (1 : ℝ → ℝ) t from congrArg
        (fun q : ℝ → ℝ => ∫ t in Ioo (0:ℝ) m, q t) he,
      setIntegral_indicator measurableSet_Iio,hs]
    simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo,sub_zero]
    exact le_max_left _ _
  · have he : (fun t => (thresholdSet f g m).indicator (1 : X × ℝ → ℝ) (x,t)) =
        (Ioi (g x)).indicator (1 : ℝ → ℝ) := by
      funext t
      have hi : (x,t) ∈ thresholdSet f g m ↔ g x < t := by
        change ((0 < f x ∧ g x < t) ∨ (f x < 0 ∧ g x < m - t)) ↔ _
        simp [hp,not_lt.mpr hp.le]
      simp only [indicator_apply,hi,mem_Ioi,Pi.one_apply]
    have hs : Ioo 0 m ∩ Ioi (g x) = Ioo (g x) m := by
      ext t
      simp only [mem_inter_iff,mem_Ioo,mem_Ioi]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hg.trans_lt h.1,h.2⟩,h.1⟩⟩
    rw [show (∫ t in Ioo (0:ℝ) m, (thresholdSet f g m).indicator (1 : X × ℝ → ℝ) (x,t)) =
      ∫ t in Ioo (0:ℝ) m, (Ioi (g x)).indicator (1 : ℝ → ℝ) t from congrArg
        (fun q : ℝ → ℝ => ∫ t in Ioo (0:ℝ) m, q t) he,
      setIntegral_indicator measurableSet_Ioi,hs]
    simp only [Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo]
    exact le_max_left _ _

theorem threshold_choice (hm : 0 < m) (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ᵐ x ∂μ, f x ≠ 0) (h0 : ∀ x, 0 ≤ g x) (hi : Integrable g μ)
    (hb : (∫ x, g x ∂μ) < m*r) :
    ∃ t ∈ Ioo 0 m, 1-r < μ.real (selected f g m t) := by
  let ν := volume.restrict (Ioo (0:ℝ) m)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let F := (thresholdSet f g m).indicator (1 : X × ℝ → ℝ)
  have hF : Integrable F (μ.prod ν) := (integrable_const (1:ℝ)).indicator
    (threshold_open hf hg m).measurableSet
  have hlow : m - (∫ x, g x ∂μ) ≤ ∫ p, F p ∂μ.prod ν := by
    have hle : (fun x => m - g x) ≤ᵐ[μ] (fun x => ∫ t, F (x,t) ∂ν) :=
      hn.mono fun x hx => threshold_length hx (h0 x) m
    have hsub : Integrable (fun x => m - g x) μ := (integrable_const m).sub hi
    have h := integral_mono_ae hsub hF.integral_prod_left hle
    rwa [integral_sub (integrable_const m) hi,integral_const,probReal_univ,one_smul,
      ← integral_prod F hF] at h
  by_contra! h
  have hu : (∫ p, F p ∂μ.prod ν) ≤ m*(1-r) := by
    rw [integral_prod_symm _ hF]
    have hle : (fun t => ∫ x, F (x,t) ∂μ) ≤ᵐ[ν] fun _ => 1-r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have he : (fun x => F (x,t)) = (selected f g m t).indicator (1 : X → ℝ) := by
        classical
        funext x
        have hx : (x,t) ∈ thresholdSet f g m ↔ x ∈ selected f g m t := Iff.rfl
        simp only [F,indicator_apply,hx,Pi.one_apply]
      change (∫ x, F (x,t) ∂μ) ≤ 1-r
      rw [he,integral_indicator_one (selected_open hf hg m t).measurableSet]
      exact h t ht
    have hh := integral_mono_ae hF.integral_prod_right (integrable_const (1-r)) hle
    unfold ν at hh
    rw [integral_const,Measure.real,Measure.restrict_apply_univ,← Measure.real_def,
      Real.volume_real_Ioo,sub_zero,max_eq_left hm.le,smul_eq_mul] at hh
    exact hh
  linarith

end Wang
