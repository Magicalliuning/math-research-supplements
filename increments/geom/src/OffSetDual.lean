import PositiveMoments
import FreeVertices
import Mathlib.Topology.UrysohnsLemma

/-! For a prescribed closed set of free points, domination off the
set is equivalent to the one-sided integral tests vanishing there. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Layer

variable {d n : ℕ} {K A : Set (V d)} {μ ν : Measure (V d)}

def Free (n : ℕ) (K A : Set (V d)) :=
  ∃ ν : Measure (V d), IsProbabilityMeasure ν ∧ ν.restrict Aᶜ ≤ uniformOn K ∧
    Joint (fixedSum n K (n • center K)) (fun _ => ν)

def Test (n : ℕ) (K A : Set (V d)) :=
  ∀ g : V d → ℝ, Continuous g → (∀ x, 0 ≤ g x) → (∀ x ∈ A, g x = 0) →
    ∃ x ∈ fixedSum n K (n • center K), ∑ i, g (x i) ≤ (n:ℝ)*∫ z, g z ∂uniformOn K

lemma off_closed (ha : IsClosed A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hs : ∀ (f : V d → ℝ), Continuous f → (∀ x, 0 ≤ f x) → (∀ x ∈ A, f x = 0) →
      (∫ x, f x ∂ν) ≤ ∫ x, f x ∂μ) :
    ν.restrict Aᶜ ≤ μ := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.restrict_apply hS]
  by_contra! hn
  obtain ⟨D,hd,hc,hlt⟩ := (hS.inter ha.measurableSet.compl).exists_lt_isCompact hn
  obtain ⟨U,hu,ho,hl⟩ := S.exists_isOpen_lt_of_lt (ν D) hlt
  have hh : Disjoint (A ∪ Uᶜ) D := by
    apply disjoint_left.mpr
    intro x hx hxd
    rcases hx with h|h
    · exact (hd hxd).2 h
    · exact h (hu (hd hxd).1)
  obtain ⟨f,h0,h1,hb⟩ := exists_continuous_zero_one_of_isClosed
    (ha.union ho.isClosed_compl) hc.isClosed hh
  have hi (ρ : Measure (V d)) [IsProbabilityMeasure ρ] : Integrable f ρ := by
    apply Integrable.of_bound f.continuous.aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2
  have hu' : (∫ x, f x ∂μ) ≤ μ.real U := by
    rw [← integral_indicator_one ho.measurableSet]
    apply integral_mono (hi μ) ((integrable_const _).indicator ho.measurableSet)
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hb x).2
    · rw [indicator_of_notMem hx]
      exact (h0 (Or.inr hx)).le
  have hd' : ν.real D ≤ ∫ x, f x ∂ν := by
    rw [← integral_indicator_one hc.measurableSet]
    apply integral_mono ((integrable_const _).indicator hc.measurableSet) (hi ν)
    intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact (h1 hx).symm.le
    · rw [indicator_of_notMem hx]
      exact (hb x).1
  have he := hs f f.continuous (fun x => (hb x).1) (fun _ hx => h0 (Or.inl hx))
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _) |>.mpr hl).not_ge
    (hd'.trans (he.trans hu'))

lemma test_of_free (hk : IsConvexBody K) (h : Free n K A) : Test n K A := by
  obtain ⟨ν,hν,hd,π,hπ,hc,hm⟩ := h
  change ∀ i, π.map (fun x => x i) = ν at hm
  have := uniformOn_probability hk
  intro g hg hn h0
  have hs (i : Fin n) : ∀ᵐ y ∂ν, y ∈ K := by
    rw [← hm i]
    apply (ae_map_iff (μ := π) (f := fun x => x i) (p := fun y => y ∈ K)
      (measurable_pi_apply i).aemeasurable hk.1.measurableSet).mpr
    exact hc.mono fun _ hx => hx.1 i
  have hi (i : Fin n) : Integrable (fun x => g (x i)) π := by
    have he := int_on_support hk.1 (hs i) hg
    rw [← hm i] at he
    exact he.comp_measurable (measurable_pi_apply i)
  have he (i : Fin n) : (∫ x, g (x i) ∂π) = ∫ y, g y ∂ν := by
    rw [← hm i]
    exact (integral_map (μ := π) (φ := fun x => x i)
      (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
  obtain ⟨x,hx,hl⟩ := sample_le hc (integrable_finsetSum (s := Finset.univ)
    (f := fun i x => g (x i)) (fun i _ => hi i))
  rw [integral_finsetSum _ (fun i _ => hi i)] at hl
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  refine ⟨x,hx,hl.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))⟩
  have hz : ∀ x ∉ Aᶜ, g x = 0 := fun x hx => h0 x (not_not.mp hx)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hz]
  exact integral_mono_measure hd (Eventually.of_forall hn) (int_on_body hk hg)

end Wang.Layer
