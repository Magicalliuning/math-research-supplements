import PaddedHull
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Rounding with a shared phase

The difference of floors of two consecutive prefix sums is read on a
translated unit cube. Translation of that cube does not change its law.
This is a statement about each row of one joint experiment.
-/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal
namespace Wang.Grid

variable {d : ℕ}

def oneDigit (p x : ℝ) (a : ℤ) :=
  {u : ℝ | ⌊u+p+x⌋ - ⌊u+p⌋ = a}

lemma oneDigit_meas (p x : ℝ) (a : ℤ) : MeasurableSet (oneDigit p x a) := by
  have h : Measurable (fun u : ℝ => ⌊u+p+x⌋ - ⌊u+p⌋) := by fun_prop
  exact h (measurableSet_singleton a)

lemma digit_integral (p x : ℝ) (a : ℤ) :
    (volume.restrict (Ico 0 1)).real (oneDigit p x a) =
      ∫ u in (0:ℝ)..1, (oneDigit 0 x a).indicator (1 : ℝ → ℝ) (u+p) := by
  have he : (fun u => (oneDigit 0 x a).indicator (1 : ℝ → ℝ) (u+p)) =
      (oneDigit p x a).indicator 1 := by
    funext u
    have hiff : u+p ∈ oneDigit 0 x a ↔ u ∈ oneDigit p x a := by
      simp only [oneDigit,mem_ofPred_eq,add_zero]
    by_cases hx : u ∈ oneDigit p x a
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc,he,
    integral_indicator_one (oneDigit_meas _ _ _)]

theorem oneDigit_shift (p x : ℝ) (a : ℤ) :
    volume (oneDigit p x a ∩ Ico 0 1) = volume (oneDigit 0 x a ∩ Ico 0 1) := by
  let f := (oneDigit 0 x a).indicator (1 : ℝ → ℝ)
  have hf : Function.Periodic f 1 := by
    intro t
    have he : t + 1 ∈ oneDigit 0 x a ↔ t ∈ oneDigit 0 x a := by
      simp only [oneDigit,mem_ofPred_eq,add_zero,add_right_comm t 1 x,Int.floor_add_one]
      omega
    unfold f
    by_cases ht : t ∈ oneDigit 0 x a
    · simp only [indicator_of_mem (he.mpr ht),indicator_of_mem ht,Pi.one_apply]
    rw [indicator_of_notMem (he.not.mpr ht),indicator_of_notMem ht]
  let ν := volume.restrict (Ico (0:ℝ) 1)
  have heq : ν.real (oneDigit p x a) = ν.real (oneDigit 0 x a) := by
    rw [digit_integral,digit_integral]
    change (∫ u in (0:ℝ)..1, f (u+p)) = ∫ u in (0:ℝ)..1, f (u+0)
    rw [intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_zero,add_comm 1 p] using hf.intervalIntegral_add_eq p 0
  have hν : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ,Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hh := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top ν _)).mp heq
  simpa only [ν,Measure.restrict_apply (oneDigit_meas _ _ _)] using hh

def phase (d : ℕ) : Measure (Vec d) := volume.restrict (tile 0)

lemma phase_prob (d : ℕ) : IsProbabilityMeasure (phase d) :=
  ⟨by rw [phase,Measure.restrict_apply_univ,tile_volume]⟩

lemma phase_ae (d : ℕ) : ∀ᵐ u ∂phase d, index u = 0 :=
  ae_restrict_mem (tile_meas 0)

lemma digit_meas (p x : Vec d) : Measurable (fun u => digit (u+p) x) :=
  (index_meas.comp ((measurable_id.add_const p).add_const x)).sub
    (index_meas.comp (measurable_id.add_const p))

lemma phase_factors (p x : Vec d) (a : Site d) :
    phase d {u | digit (u+p) x = a} =
      ∏ i, volume (oneDigit (p i) (x i) (a i) ∩ Ico 0 1) := by
  have he : {u | digit (u+p) x = a} ∩ tile 0 =
      univ.pi fun i => oneDigit (p i) (x i) (a i) ∩ Ico 0 1 := by
    ext u
    simp only [mem_inter_iff,mem_ofPred_eq,tile_eq,Set.mem_pi,mem_univ,true_implies,
      Pi.zero_apply,Int.cast_zero,zero_add,funext_iff,digit,index,Pi.add_apply,Pi.sub_apply,
      oneDigit,forall_and]
  have hm : MeasurableSet {u | digit (u+p) x = a} := (digit_meas p x) (measurableSet_singleton a)
  rw [phase,Measure.restrict_apply hm,
    he,volume_pi,Measure.pi_pi]

theorem phase_shift (p x : Vec d) (a : Site d) :
    phase d {u | digit (u+p) x = a} = phase d {u | index (u+x) = a} := by
  have he : phase d {u | digit (u+p) x = a} = phase d {u | digit (u+0) x = a} := by
    rw [phase_factors,phase_factors]
    exact Finset.prod_congr rfl fun i _ => oneDigit_shift _ _ _
  rw [he]
  apply measure_congr
  filter_upwards [phase_ae d] with u hu
  change (digit (u+0) x = a) = (index (u+x) = a)
  rw [add_zero,digit,hu,sub_zero]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X p : Ω → Vec d} {K : Set (Vec d)}

theorem digit_capacity (hx : Measurable X) (hp : Measurable p)
    (hm : P.map X = uniform volume K) (δ : Vec d) (a : Site d) :
    P.prod (phase d) {w | digit (w.2 + p w.1) (X w.1+δ) = a} ≤ (volume K)⁻¹ := by
  have := phase_prob d
  let F := {w : Ω × Vec d | digit (w.2 + p w.1) (X w.1+δ) = a}
  let G := {w : Ω × Vec d | index (w.2 + (X w.1+δ)) = a}
  have hf : MeasurableSet F := by
    have h₁ := measurable_snd.add (hp.comp (measurable_fst (β := Vec d)))
    have h₂ : Measurable (fun w : Ω × Vec d => X w.1+δ) := (hx.comp measurable_fst).add_const _
    exact ((index_meas.comp (h₁.add h₂)).sub (index_meas.comp h₁)) (measurableSet_singleton a)
  have hg : MeasurableSet G :=
    (index_meas.comp (measurable_snd.add ((hx.comp measurable_fst).add_const δ)))
      (measurableSet_singleton a)
  have he : P.prod (phase d) F = P.prod (phase d) G := by
    rw [Measure.prod_apply hf,Measure.prod_apply hg]
    exact lintegral_congr fun w => phase_shift (p w) (X w + δ) a
  change P.prod (phase d) F ≤ _
  rw [he,Measure.prod_apply_symm hg]
  apply le_trans (b := ∫⁻ _u, (volume K)⁻¹ ∂phase d)
  · apply lintegral_mono
    intro u
    let S := (fun y : Vec d => (u+δ) + y) ⁻¹' tile a
    have hs : MeasurableSet S := (measurable_const.add measurable_id) (tile_meas a)
    have hpre : (fun w => (w,u)) ⁻¹' G = X ⁻¹' S := by
      ext w
      change index (u + (X w + δ)) = a ↔ index (u+δ+X w) = a
      rw [add_comm (X w) δ,add_assoc]
    change P _ ≤ _
    rw [hpre,← Measure.map_apply hx hs,hm,uniform,Measure.smul_apply,smul_eq_mul]
    apply mul_le_of_le_one_right'
    exact (Measure.restrict_le_self _).trans (by
      unfold S
      rw [measure_preimage_add,tile_volume])
  rw [lintegral_const,measure_univ,mul_one]

end Wang.Grid
