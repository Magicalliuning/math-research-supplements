import SphereLaw
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/- The same Haar unitary acts on all rows. Its averaged test at any fixed
unit vector agrees with the simplex law by transitivity and Fubini. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

abbrev Uni (m : ℕ) := ↥(unitary (H m →L[ℂ] H m))
variable {m : ℕ}

instance starContinuous : ContinuousStar (H m →L[ℂ] H m) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

instance uniCompact [NeZero m] : CompactSpace (Uni m) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_sphere (0 : H m →L[ℂ] H m) 1).of_isClosed_subset isClosed_unitary ?_
  intro x hx
  rw [Metric.mem_sphere, dist_zero_right]
  exact CStarRing.norm_of_mem_unitary hx

def act (u : Uni m) : H m ≃ₗᵢ[ℂ] H m := Unitary.linearIsometryEquiv u⁻¹

lemma act_cont (m : ℕ) : Continuous (fun p : Uni m × H m => act p.1 p.2) :=
  (continuous_fst.inv.subtype_val).clm_apply continuous_snd

lemma act_right (u v : Uni m) (y : H m) :
    act (v*u) (Unitary.linearIsometryEquiv v y) = act u y := by
  change Unitary.linearIsometryEquiv ((v*u)⁻¹) (Unitary.linearIsometryEquiv v y) = _
  change (Unitary.linearIsometryEquiv ((v*u)⁻¹) * Unitary.linearIsometryEquiv v) y = _
  rw [← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rfl

lemma basis_at [NeZero m] {v : H m} (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin m) ℂ (H m), b 0 = v := by
  let t : Set (Fin m) := {0}
  have ho : Orthonormal ℂ (t.domRestrict (fun _ => v)) := by
    refine ⟨fun _ => hv, ?_⟩
    intro i j hij
    exact (hij (Subtype.ext (i.property.trans j.property.symm))).elim
  have hc : Module.finrank ℂ (H m) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hc ho
  exact ⟨b,hb 0 (mem_singleton 0)⟩

lemma transitive_unit [NeZero m] {v w : H m} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ u : Uni m, Unitary.linearIsometryEquiv u v = w := by
  obtain ⟨b,hb⟩ := basis_at hv
  obtain ⟨c,hc⟩ := basis_at hw
  refine ⟨Unitary.linearIsometryEquiv.symm (b.equiv c (Equiv.refl _)), ?_⟩
  rw [MulEquiv.apply_symm_apply, ← hb, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hc]

def circular (m : ℕ) [NeZero m] : Measure (Uni m) :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts (Uni m))

instance circular_prob [NeZero m] : IsProbabilityMeasure (circular m) := by
  constructor
  exact Measure.haarMeasure_self
    (K₀ := (⟨⟨univ,isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts (Uni m)))

instance circular_left [NeZero m] : (circular m).IsMulLeftInvariant := by
  unfold circular
  infer_instance

lemma orbit_mean [NeZero m] {v w : H m} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (f : Vec m → ℝ) :
    (∫ u, f (bits (act u w)) ∂circular m) =
      ∫ u, f (bits (act u v)) ∂circular m := by
  obtain ⟨g,rfl⟩ := transitive_unit hv hw
  rw [← integral_mul_left_eq_self (μ := circular m)
      (fun u => f (bits (act u (Unitary.linearIsometryEquiv g v)))) g]
  simp only [act_right]

lemma bits_invariant (hm : 0 < m) (u : H m ≃ₗᵢ[ℂ] H m)
    {f : Vec m → ℝ} (hf : Continuous f) :
    (∫ x, f (bits (u (direction x))) ∂diskLaw m) =
      ∫ y, f y ∂simple m := by
  have hD : Measurable ((bits (m := m)) ∘ direction) :=
    (bits_cont m).measurable.comp (dir_meas m)
  have hC : Measurable (rotate u) := (rotate u).toContinuousLinearEquiv.continuous.measurable
  have he : (diskLaw m).map (fun x => bits (u (direction x))) = simple m := by
    conv_rhs => rw [simple, ← rotate_preserves hm u, Measure.map_map hD hC]
    simp only [Function.comp_def, dir_rotate]
  rw [← he]
  exact (integral_map ((bits_cont m).measurable.comp
    (u.continuous.measurable.comp (dir_meas m))).aemeasurable hf.aestronglyMeasurable).symm

def twoTest (f : Vec m → ℝ) (u : Uni m) (x : CVec m) := f (bits (act u (direction x)))

lemma twoTest_meas {f : Vec m → ℝ} (hf : Continuous f) :
    Measurable (Function.uncurry (twoTest f)) := by
  have hp : Measurable (fun p : Uni m × CVec m => (p.1,direction p.2)) :=
    measurable_fst.prodMk ((dir_meas m).comp measurable_snd)
  have ha := (act_cont m).measurable.comp hp
  exact hf.measurable.comp ((bits_cont m).measurable.comp ha)

lemma twoTest_int [NeZero m] {f : Vec m → ℝ} (hf : Continuous f) :
    Integrable (Function.uncurry (twoTest f)) ((circular m).prod (diskLaw m)) := by
  have := disk_prob (NeZero.pos m)
  obtain ⟨C,hC⟩ := (isCompact_stdSimplex ℝ (Fin m)).exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const C).mono' (twoTest_meas hf).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (dir_unit m)] with p hp
  exact hC (bits (act p.1 (direction p.2))) (bits_mem (((act p.1).norm_map _).trans hp))

lemma unitary_mean [NeZero m] {v : H m} (hv : ‖v‖ = 1)
    {f : Vec m → ℝ} (hf : Continuous f) :
    (∫ u, f (bits (act u v)) ∂circular m) = ∫ y, f y ∂simple m := by
  have hm := NeZero.pos m
  have := disk_prob hm
  let F := twoTest f
  have hi := twoTest_int hf
  have he : (∫ u, ∫ x, F u x ∂diskLaw m ∂circular m) = ∫ y, f y ∂simple m := by
    have hw (u) : (∫ x, F u x ∂diskLaw m) = ∫ y, f y ∂simple m :=
      bits_invariant hm (act u) hf
    simp only [hw, integral_const, probReal_univ, one_smul]
  rw [← he, integral_integral_swap hi]
  have hk (a : ℝ) : (∫ _ : CVec m, a ∂diskLaw m) = a := by
    rw [integral_const, probReal_univ, one_smul]
  conv_lhs => rw [← hk (∫ u, f (bits (act u v)) ∂circular m)]
  apply integral_congr_ae
  filter_upwards [dir_unit m] with x hx
  exact (orbit_mean hv hx f).symm

end SimplexCone
