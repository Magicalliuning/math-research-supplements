import FaceDown

/-!
# A single injection encoding both orders of moments

The upper moments lie in the kernel of the down map. In the
complementary space, record the order where propagation stopped.
-/
namespace VCShadow.FieldProof
open Finset
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {r d : ℕ} {f : (shadow r F → K) →ₗ[K] (shadow d F → K)}
    {μ : F → K} {S : Finset α}

def combined (f : (shadow r F → K) →ₗ[K] (shadow d F → K)) :
    (F → K) →ₗ[K] (shadow d F → K) :=
  incidence K d F + f.comp (incidence K r F)

variable [Fintype α]

theorem Level.recover (h : Level K r F) (hsc : GoodScalars K d) (hr : r < d)
    (hf : (down K d r F).comp f = LinearMap.id) (μ : F → K) :
    down K d r F (combined f μ) = incidence K r F μ := by
  have h0 : down K d r F (incidence K d F μ) = 0 := by
    funext R
    exact h.annihilates hsc hr μ (mem_shadow.mp R.property).1
  have hs : down K d r F (f (incidence K r F μ)) = incidence K r F μ :=
    DFunLike.congr_fun hf (incidence K r F μ)
  rw [combined,LinearMap.add_apply,LinearMap.comp_apply,map_add,h0,zero_add,hs]

theorem Level.two_zero (h : Level K r F) (hsc : GoodScalars K d) (hr : r ≤ d)
    (hz : incidence K r F μ = 0) (hs : S.card ≤ d)
    (ht : moment (incidence K d F μ) S = 0) : moment μ S = 0 := by
  rcases le_or_gt S.card r with hle | hgt
  · exact h.lower_zero hsc hr hz hle
  obtain ⟨c,hc,he⟩ := h.through hsc μ hgt hs
  exact (mul_eq_zero.mp ((he S rfl).symm.trans ht)).resolve_left hc

theorem Level.combined_injective (h : Level K r F) (hsc : GoodScalars K d) (hr : r < d)
    (hf : (down K d r F).comp f = LinearMap.id) (hac : IsAC F) (hv : F.vcDim ≤ d) :
    Function.Injective (combined f) := by
  intro μ ν he
  have hz : combined f (μ - ν) = 0 := by rw [map_sub,he,sub_self]
  have hlow := (h.recover hsc hr hf (μ - ν)).symm
  rw [hz,map_zero] at hlow
  rw [combined,LinearMap.add_apply,LinearMap.comp_apply,hlow,map_zero,add_zero] at hz
  refine sub_eq_zero.mp (low_moments_injective hac hv ?_)
  intro S hs
  exact h.two_zero hsc hr.le hlow hs (by rw [hz]; simp [moment])

theorem Level.bound (h : Level K r F) (hsc : GoodScalars K d) (hr : r < d)
    (hl : ∀ A ∈ F, d + r ≤ A.card) (hac : IsAC F) (hv : F.vcDim ≤ d) :
    F.card ≤ (shadow d F).card := by
  obtain ⟨f,hf⟩ := down_split hsc hr.le hl
  have hdim := LinearMap.finrank_le_finrank_of_injective
    (h.combined_injective hsc hr hf hac hv)
  simpa only [Module.finrank_pi,Fintype.card_coe] using hdim

theorem Level.lift_kernel (h : Level K r F) (hsc : GoodScalars K d) (hr : r < d)
    (hl : ∀ A ∈ F, d + r ≤ A.card) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (he : F.card = (shadow d F).card)
    (v : shadow d F → K) (hz : down K d r F v = 0) :
    ∃ μ : F → K, incidence K d F μ = v ∧ incidence K r F μ = 0 := by
  obtain ⟨f,hf⟩ := down_split hsc hr.le hl
  have hsur : Function.Surjective (combined f) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := combined f) ?_).mp (h.combined_injective hsc hr hf hac hv)
    simpa only [Module.finrank_pi,Fintype.card_coe] using he
  obtain ⟨μ,hμ⟩ := hsur v
  have h0 := (h.recover hsc hr hf μ).symm
  rw [hμ,hz] at h0
  rw [combined,LinearMap.add_apply,LinearMap.comp_apply,h0,map_zero,add_zero] at hμ
  exact ⟨μ,hμ,h0⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Level.combined_injective
#print axioms VCShadow.FieldProof.Level.bound
#print axioms VCShadow.FieldProof.Level.lift_kernel
