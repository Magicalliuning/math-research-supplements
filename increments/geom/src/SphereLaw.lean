import CellLaw
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- The normalized point of the punctured complex unit ball is rotation
invariant. Its squared coordinates have the forward simplex law. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

abbrev H (m : ℕ) := EuclideanSpace ℂ (Fin m)

variable {m : ℕ}

def liftC (z : CVec m) : H m := WithLp.toLp 2 z
def bits (v : H m) := squares v.ofLp
def direction (z : CVec m) : H m := ‖liftC z‖⁻¹ • liftC z
def diskLaw (m : ℕ) := (volume (shell m))⁻¹ • volume.restrict (shell m)
def simple (m : ℕ) := (diskLaw m).map ((bits (m := m)) ∘ direction)

lemma lift_cont (m : ℕ) : Continuous (liftC (m := m)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => ℂ)).symm.continuous

lemma bits_cont (m : ℕ) : Continuous (bits (m := m)) :=
  squares_cont.comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => ℂ)).continuous

lemma bits_sum (x : H m) : ∑ i, bits x i = ‖x‖^2 :=
  (PiLp.norm_sq_eq_of_L2 (fun _ : Fin m => ℂ) x).symm

lemma bits_mem {x : H m} (hx : ‖x‖ = 1) : bits x ∈ Δ m :=
  ⟨fun _ => sq_nonneg _, by rw [bits_sum, hx, one_pow]⟩

lemma dir_meas (m : ℕ) : Measurable (direction (m := m)) :=
  (lift_cont m).norm.measurable.inv.smul (lift_cont m).measurable

lemma dir_bits (x : CVec m) : bits (direction x) = normalizeCell (squares x) := by
  funext i
  change ‖‖liftC x‖⁻¹ • x i‖^2 = ‖x i‖^2 / (∑ j, bits (liftC x) j)
  rw [bits_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_pow, inv_pow, div_eq_mul_inv, mul_comm]

lemma shell_norm (x : CVec m) : x ∈ shell m ↔ ‖liftC x‖^2 ∈ Ioc (0:ℝ) 1 := by
  rw [← bits_sum]
  rfl

lemma shell_pos (hm : 0 < m) : 0 < volume (shell m) := by
  let i : Fin m := ⟨0,hm⟩
  let z : CVec m := Pi.single i (2:ℂ)⁻¹
  let A := (fun x : CVec m => ∑ j, ‖x j‖^2) ⁻¹' Ioo (0:ℝ) 1
  have ho : IsOpen A := isOpen_Ioo.preimage (by fun_prop)
  have hn : z ∈ A := by
    change ∑ j, ‖z j‖^2 ∈ Ioo (0:ℝ) 1
    rw [Finset.sum_eq_single i]
    · norm_num [z, mem_Ioo]
    · intro j _ hj
      simp [z, hj]
    · simp
  exact (ho.measure_pos volume ⟨z,hn⟩).trans_le (measure_mono
    (show A ⊆ shell m from fun _ h => Ioo_subset_Ioc_self h))

lemma shell_finite (m : ℕ) : volume (shell m) < ⊤ :=
  (measure_mono (shell_box m)).trans_lt
    (isCompact_univ_pi (fun _ => isCompact_closedBall (0:ℂ) 1)).measure_lt_top

lemma disk_prob (hm : 0 < m) : IsProbabilityMeasure (diskLaw m) := by
  constructor
  rw [diskLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (shell_pos hm).ne' (shell_finite m).ne]

lemma dir_unit (m : ℕ) : ∀ᵐ x ∂diskLaw m, ‖direction x‖ = 1 := by
  apply Eventually.filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [ae_restrict_mem (shell_meas m)] with x hx
  have hp := ((shell_norm x).mp hx).1
  have hn : ‖liftC x‖ ≠ 0 := by intro he; rw [he] at hp; norm_num at hp
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]

lemma simple_law (hm : 2 ≤ m) : Law (simple m) := by
  have := disk_prob (show 0 < m by omega)
  have hp := Measure.isProbabilityMeasure_map (μ := diskLaw m) squares_cont.measurable.aemeasurable
  have he : (bits (m := m)) ∘ direction = normalizeCell ∘ squares := funext dir_bits
  rw [simple, he, ← Measure.map_map (normCell_meas m) squares_cont.measurable]
  rw [diskLaw, Measure.map_smul, squares_shell, smul_smul] at hp ⊢
  exact normalized_law hm _ hp

def rotate (u : H m ≃ₗᵢ[ℂ] H m) : CVec m ≃ₗ[ℝ] CVec m :=
  let v := WithLp.linearEquiv 2 ℂ (CVec m)
  ((v.symm.trans u.toLinearEquiv).trans v).restrictScalars ℝ

lemma lift_rotate (u : H m ≃ₗᵢ[ℂ] H m) (x : CVec m) :
    liftC (rotate u x) = u (liftC x) := rfl

lemma dir_rotate (u : H m ≃ₗᵢ[ℂ] H m) (x : CVec m) :
    direction (rotate u x) = u (direction x) := by
  rw [direction, lift_rotate, u.norm_map, direction]
  exact ((u.restrictScalars ℝ).map_smul _ _).symm

lemma rotate_preserves (hm : 0 < m) (u : H m ≃ₗᵢ[ℂ] H m) :
    (diskLaw m).map (rotate u) = diskLaw m := by
  have hs : rotate u ⁻¹' shell m = shell m := by
    ext x; rw [mem_preimage, shell_norm, lift_rotate, u.norm_map, shell_norm]
  have hi : rotate u '' shell m = shell m := by
    exact (congrArg (fun S => rotate u '' S) hs).symm.trans
      (image_preimage_eq _ (rotate u).surjective)
  have hv (S : Set (CVec m)) : volume (rotate u '' S) =
      ENNReal.ofReal |LinearMap.det (rotate u).toLinearMap| * volume S :=
    Measure.addHaar_image_linearMap volume (rotate u).toLinearMap S
  have hdet : ENNReal.ofReal |LinearMap.det (rotate u).toLinearMap| = 1 := by
    apply (ENNReal.mul_left_inj (shell_pos hm).ne' (shell_finite m).ne).mp
    rw [← hv, hi, one_mul]
  have hu : Measurable (rotate u) := (rotate u).toContinuousLinearEquiv.continuous.measurable
  have hp : (volume : Measure (CVec m)).map (rotate u) = volume := by
    ext S hS
    rw [Measure.map_apply hu hS]
    have he := hv (rotate u ⁻¹' S)
    rw [image_preimage_eq _ (rotate u).surjective, hdet, one_mul] at he
    exact he.symm
  rw [diskLaw, Measure.map_smul]
  congr 1
  exact (congrArg (fun S => (volume.restrict S).map (rotate u)) hs).symm.trans
    ((Measure.restrict_map hu
      (shell_meas m)).symm.trans (congrArg (fun ρ => ρ.restrict (shell m)) hp))

end SimplexCone
