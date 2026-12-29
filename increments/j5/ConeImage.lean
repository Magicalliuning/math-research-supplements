import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! A closed-image alternative for pointed feasibility problems.
The kernel condition is checked on the cone only. -/
noncomputable section
open Set Filter Topology
namespace Qutrit.U117
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cone_coercive (L : E →ₗ[ℝ] F) {C : Set E} (hc : IsClosed C)
    (hs : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hk : ∀ x ∈ C, L x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, c * ‖x‖ ≤ ‖L x‖ := by
  let S := Metric.sphere (0 : E) 1 ∩ C
  have hz (x : E) (hx : x ∈ C) (hn : x ≠ 0) : ‖x‖⁻¹ • x ∈ S :=
    ⟨by simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)], hs x hx _ (by positivity)⟩
  by_cases he : S.Nonempty
  · have hcompact : IsCompact S := (isCompact_sphere _ _).inter_right hc
    obtain ⟨v,hv,hm⟩ := hcompact.exists_isMinOn he L.continuous_of_finiteDimensional.norm.continuousOn
    have hne : L v ≠ 0 := by
      intro h
      have hh := hv.1
      rw [hk v hv.2 h] at hh
      simp at hh
    refine ⟨‖L v‖,norm_pos_iff.mpr hne,fun x hx => ?_⟩
    by_cases h : x = 0
    · simp [h]
    have hl : ‖L v‖ ≤ ‖L (‖x‖⁻¹ • x)‖ := hm (hz x hx h)
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← div_eq_inv_mul,le_div_iff₀ (norm_pos_iff.mpr h)] at hl
    exact hl
  · refine ⟨1,one_pos,fun x hx => ?_⟩
    have heq : x = 0 := by_contra fun h => he ⟨_,hz x hx h⟩
    simp [heq]

theorem closed_cone_image (L : E →ₗ[ℝ] F) {C : Set E} (hc : IsClosed C)
    (hs : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hk : ∀ x ∈ C, L x = 0 → x = 0) : IsClosed (L '' C) := by
  obtain ⟨c,hc0,hbound⟩ := cone_coercive L hc hs hk
  apply isClosed_of_closure_subset
  intro y hy
  let D := Metric.closedBall (0 : E) ((‖y‖+1)/c) ∩ C
  have hD : IsCompact D := (isCompact_closedBall _ _).inter_right hc
  have hm : y ∈ closure (L '' D) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    have hp : {z : F | ‖z‖ < ‖y‖+1} ∈ 𝓝 y :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    obtain ⟨_,⟨hz,hn⟩,x,hx,rfl⟩ := mem_closure_iff_nhds.mp hy _ (inter_mem hU hp)
    refine ⟨_,hz,x,⟨?_,hx⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hc0,mul_comm]
    exact (hbound x hx).trans (le_of_lt hn)
  rw [(hD.image L.continuous_of_finiteDimensional).isClosed.closure_eq] at hm
  exact image_mono inter_subset_right hm

theorem cone_alternative (L : E →ₗ[ℝ] F) {C : Set E} (hc : IsClosed C)
    (hcv : Convex ℝ C) (h0 : 0 ∈ C)
    (hs : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hk : ∀ x ∈ C, L x = 0 → x = 0) (y : F) :
    y ∈ L '' C ↔ ∀ f : F →ₗ[ℝ] ℝ, (∀ x ∈ C, 0 ≤ f (L x)) → 0 ≤ f y := by
  constructor
  · rintro ⟨x,hx,rfl⟩ f hf
    exact hf x hx
  · intro h
    by_contra hn
    obtain ⟨f,t,hy,hf⟩ := geometric_hahn_banach_point_closed (hcv.linear_image L)
      (closed_cone_image L hc hs hk) hn
    have ht : t < 0 := by simpa using hf _ ⟨_,h0,rfl⟩
    have hp : ∀ x ∈ C, 0 ≤ f (L x) := by
      intro x hx
      by_contra! hneg
      have hh := hf _ ⟨_,hs x hx (t / f (L x)) (div_nonneg_of_nonpos ht.le hneg.le),rfl⟩
      rw [map_smul,map_smul,smul_eq_mul,div_mul_cancel₀ _ hneg.ne] at hh
      exact (lt_irrefl _) hh
    exact (hy.trans ht).not_ge (h f.toLinearMap hp)

#print axioms cone_alternative
end Qutrit.U117
