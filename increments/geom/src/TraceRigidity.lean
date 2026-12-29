import PotentialLaw
import FreeVertices
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! If all projected absolute deviations decrease, a single reverse
second-moment inequality forces equality of the original measures. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Width

abbrev Ax (d : ℕ) := V d →L[ℝ] ℝ
abbrev Cut (d : ℕ) := Ax d × ℝ

def width {d : ℕ} (q : Cut d) (x : V d) := |q.1 x - q.2|
def energy {d : ℕ} (x : V d) := ‖x‖^2

variable {d : ℕ} {K : Set (V d)} {μ ν : Measure (V d)}

lemma width_cont (q : Cut d) : Continuous (width q) := by unfold width; fun_prop
lemma energy_cont : Continuous (energy (d := d)) := by unfold energy; fun_prop

def Below (μ ν : Measure (V d)) : Prop :=
  ∀ q, (∫ x, width q x ∂μ) ≤ ∫ x, width q x ∂ν

lemma Below.pot (h : Below μ ν) (L : Ax d) (t : ℝ) :
    Width.pot (μ.map L) t ≤ Width.pot (ν.map L) t := by
  have hc : Continuous fun x : ℝ => |x-t| := by fun_prop
  rw [Width.pot,Width.pot,integral_map L.continuous.measurable.aemeasurable
    hc.aestronglyMeasurable,integral_map L.continuous.measurable.aemeasurable
      hc.aestronglyMeasurable]
  exact h (L,t)

lemma proj_bound (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K)
    (hn : ∀ᵐ x ∂ν, x ∈ K) (L : Ax d) :
    ∃ B, (∀ᵐ x ∂μ.map L, |x| ≤ B) ∧ ∀ᵐ x ∂ν.map L, |x| ≤ B := by
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuousOn L.continuous.continuousOn
  have ht (x : V d) (hx : x ∈ K) : |L x| ≤ B := hb x hx
  have hc : MeasurableSet {x : ℝ | |x| ≤ B} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  exact ⟨B,(ae_map_iff L.continuous.measurable.aemeasurable hc).mpr (hm.mono ht),
    (ae_map_iff L.continuous.measurable.aemeasurable hc).mpr (hn.mono ht)⟩

lemma map_sq (L : Ax d) (μ : Measure (V d)) :
    (∫ x, x^2 ∂μ.map L) = ∫ x, (L x)^2 ∂μ :=
  integral_map L.continuous.measurable.aemeasurable
    (show Continuous fun x : ℝ => x^2 by fun_prop).aestronglyMeasurable

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma Below.variance (h : Below μ ν) (hk : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) (hn : ∀ᵐ x ∂ν, x ∈ K) (L : Ax d) :
    (∫ x, (L x)^2 ∂μ) ≤ ∫ x, (L x)^2 ∂ν := by
  have := Measure.isProbabilityMeasure_map (μ := μ) L.continuous.measurable.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) L.continuous.measurable.aemeasurable
  obtain ⟨B,hμ,hν⟩ := proj_bound hk hm hn L
  rw [← map_sq,← map_sq]
  exact square_le hμ hν (h.pot L)

lemma coordinate_sum (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) (A : V d →L[ℝ] V d) :
    (∫ x, ‖A x‖^2 ∂μ) = ∑ i : Fin d, ∫ x, (A x i)^2 ∂μ := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum _ (fun i _ =>
    int_on_support hk hm (show Continuous fun x => (A x i)^2 by fun_prop))

lemma Below.pull_energy (h : Below μ ν) (hk : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) (hn : ∀ᵐ x ∂ν, x ∈ K) (A : V d →L[ℝ] V d) :
    (∫ x, ‖A x‖^2 ∂μ) ≤ ∫ x, ‖A x‖^2 ∂ν := by
  rw [coordinate_sum hk hm A,coordinate_sum hk hn A]
  exact Finset.sum_le_sum fun i _ =>
    h.variance hk hm hn ((EuclideanSpace.proj i).comp A)

def residual (v : V d) : V d →L[ℝ] V d :=
  (‖v‖^2 : ℝ) • ContinuousLinearMap.id ℝ (V d) - (innerSL ℝ v).smulRight v

lemma residual_norm (v x : V d) :
    ‖residual v x‖^2 = (‖v‖^2)^2 * energy x - ‖v‖^2 * ⟪v,x⟫^2 := by
  change ‖(‖v‖^2 : ℝ) • x - ⟪v,x⟫ • v‖^2 = _
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm v x,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),mul_pow (|⟪v,x⟫|),sq_abs,energy]
  ring

lemma residual_mean (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) (v : V d) :
    (∫ x, ‖residual v x‖^2 ∂μ) = (‖v‖^2)^2 * (∫ x, energy x ∂μ)
      - ‖v‖^2 * ∫ x, ⟪v,x⟫^2 ∂μ := by
  simp only [residual_norm]
  have hi := int_on_support hk hm (show Continuous (fun x => ⟪v,x⟫^2) by fun_prop)
  rw [integral_sub ((int_on_support hk hm energy_cont).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul]

lemma Below.reverse (h : Below μ ν) (hk : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) (hn : ∀ᵐ x ∂ν, x ∈ K)
    (he : (∫ x, energy x ∂ν) ≤ ∫ x, energy x ∂μ) (v : V d) :
    (∫ x, ⟪v,x⟫^2 ∂ν) ≤ ∫ x, ⟪v,x⟫^2 ∂μ := by
  by_cases hv : v = 0
  · simp [hv]
  have hle := h.pull_energy hk hm hn (residual v)
  rw [residual_mean hk hm,residual_mean hk hn] at hle
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (‖v‖^2))]

theorem trace_rigidity (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) (hn : ∀ᵐ x ∂ν, x ∈ K)
    (h : Below μ ν) (he : (∫ x, energy x ∂ν) ≤ ∫ x, energy x ∂μ) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  let v := (InnerProductSpace.toDual ℝ (V d)).symm L
  have hv (x : V d) : L x = ⟪v,x⟫ :=
    (congrArg (fun f : Ax d => f x) ((InnerProductSpace.toDual ℝ (V d)).apply_symm_apply L)).symm
  have := Measure.isProbabilityMeasure_map (μ := μ) L.continuous.measurable.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) L.continuous.measurable.aemeasurable
  obtain ⟨B,hμ,hν⟩ := proj_bound hk hm hn L
  have hs : (∫ x, x^2 ∂ν.map L) ≤ ∫ x, x^2 ∂μ.map L := by
    rw [map_sq,map_sq]
    simp only [hv]
    exact h.reverse hk hm hn he v
  have hp := pot_ext hμ hν (pot_exact hμ hν (h.pot L) hs)
  have hc := congrArg (fun σ => charFunDual σ (ContinuousLinearMap.id ℝ ℝ)) hp
  simp only [charFunDual_map] at hc
  exact hc

end Wang.Width
