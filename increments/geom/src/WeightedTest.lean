import FrameExist
import UnitaryAverage

/- Exact weighted simplex mixing in the form needed by the compact dual.
Zero weights are allowed. No regularity of a frame as a function of w
is needed since this inequality is pointwise in the weights. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {m n : ℕ}

lemma norm_direction [NeZero m] (x : H m) :
    ∃ y : H m, ‖y‖ = 1 ∧ ‖x‖ • y = x := by
  by_cases h : x = 0
  · exact ⟨EuclideanSpace.basisFun (Fin m) ℂ 0,
      (EuclideanSpace.basisFun (Fin m) ℂ).orthonormal.1 _, by simp [h]⟩
  refine ⟨‖x‖⁻¹ • x, ?_, smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀
    (norm_ne_zero_iff.mpr h)]

lemma frame_coord {w : Vec n} {v : Fin n → H m} (hv : Frame w v)
    {y : Fin n → H m} (he : ∀ i, ‖v i‖ • y i = v i) (x : H m) :
    (∑ i, w i * ‖inner ℂ x (y i)‖^2) = ‖x‖^2 := by
  rw [← hv.2 x]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← he i, inner_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    mul_pow, hv.1 i]

lemma frame_bits {w : Vec n} {v : Fin n → H m} (hv : Frame w v)
    {y : Fin n → H m} (he : ∀ i, ‖v i‖ • y i = v i) (u : H m ≃ₗᵢ[ℂ] H m) (j : Fin m) :
    (∑ i, w i * bits (u (y i)) j) = 1 := by
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  have ht := frame_coord hv he (u.symm (b j))
  rw [u.symm.norm_map, b.orthonormal.1, one_pow] at ht
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro i _
  rw [← u.inner_map_map, u.apply_symm_apply]
  exact congrArg (fun z : ℂ => w i * ‖z‖^2)
    (EuclideanSpace.basisFun_inner (Fin m) ℂ (u (y i)) j).symm

lemma weighted_units [NeZero m] (w : Vec n) {T : ℝ} (ht : 0 < T)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) T) (hs : ∑ i, w i = (m:ℝ)*T) :
    ∃ y : Fin n → H m, (∀ i, ‖y i‖ = 1) ∧
      ∀ (u : H m ≃ₗᵢ[ℂ] H m) (j : Fin m), ∑ i, w i * bits (u (y i)) j = T := by
  let r := fun i => w i / T
  have hr (i) : r i ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hw i).1 ht.le, (div_le_one ht).mpr (hw i).2⟩
  have hr' : ∑ i, r i = (m:ℝ) := by
    dsimp only [r]
    rw [← Finset.sum_div, hs, mul_div_cancel_right₀ _ ht.ne']
  obtain ⟨v,hv⟩ := frame_exists r hr hr'
  choose y hy he using fun i => norm_direction (v i)
  refine ⟨y,hy,fun u j => ?_⟩
  apply (div_eq_one_iff_eq ht.ne').mp
  rw [Finset.sum_div, ← frame_bits hv he u j]
  exact Finset.sum_congr rfl fun i _ => by unfold r; ring

lemma integral_orbit_exists [NeZero m] (y : H m) {f : Vec m → ℝ} (hf : Continuous f) :
    Integrable (fun u : Uni m => f (bits (act u y))) (circular m) := by
  have hi : Continuous (fun u : Uni m => (u⁻¹).val) := continuous_inv.subtype_val
  have ha : Continuous (fun u : Uni m => (u⁻¹).val y) := hi.clm_apply continuous_const
  have hc : Continuous (fun u : Uni m => f (bits ((u⁻¹).val y))) := hf.comp ((bits_cont m).comp ha)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

theorem weighted_test (hm : 2 ≤ m) (w : Vec n) {T : ℝ} (ht : 0 < T)
    (hw : ∀ i, w i ∈ Icc (0:ℝ) T) (hs : ∑ i, w i = (m:ℝ)*T)
    (f : Fin n → Vec m → ℝ) (hf : ∀ i, Continuous (f i)) {B : ℝ}
    (h : ∀ z : Fin n → Vec m, (∀ i, z i ∈ Δ m) →
      (∀ j, (∑ i, w i * z i j) = T) → B ≤ ∑ i, f i (z i)) :
    B ≤ ∑ i, ∫ z, f i z ∂simple m := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨y,hy,he⟩ := weighted_units (m := m) w ht hw hs
  let F := fun i (u : Uni m) => f i (bits (act u (y i)))
  have hi (i) : Integrable (F i) (circular m) := integral_orbit_exists (y i) (hf i)
  have hb : (fun _ : Uni m => B) ≤ (fun u => ∑ i, F i u) :=
    fun u => h (fun i => bits (act u (y i)))
      (fun i => bits_mem (((act u).norm_map _).trans (hy i))) (he (act u))
  have hi' := integral_mono (integrable_const B) (integrable_finsetSum _ (fun i _ => hi i)) hb
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hi i)] at hi'
  refine hi'.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  exact unitary_mean (hy i) (hf i)

end SimplexCone
