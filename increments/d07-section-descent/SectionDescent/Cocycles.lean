import Mathlib
import SectionDescent.FiniteDiagrams

/-!
# Interpolation from all finite coefficient groups

In the fundamental-group formulation of nonabelian H¹, test every continuous
crossed homomorphism into a finite group with continuous Galois action. A
passing family need not choose compatible global classes. The constant tests
supply an initial section. Twisting each finite image by that section turns
the general tests into geometric lifting problems.

See Harari and Stix, *Descent obstruction and fundamental exact sequence*,
Propositions 1.2 and 1.5. The statements here concern the group-theoretic
tests. They do not construct adelic points or the scheme-theoretic twists.
-/

set_option autoImplicit false
noncomputable section
namespace SectionDescent
open CategoryTheory AlgebraicGeometry SectionsAndComplements
variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ξ : GeomPoint X}
variable {ι : Type*} {L : ι → Type} [∀ v, Field (L v)]
variable {r : ∀ v, Gal (L v) →ₜ* Gal K}
variable (loc : ∀ v, LocalSection X ξ (L v) (r v))

/-- A continuous projection compatible with the given action on constants. -/
structure Projection (ξ : GeomPoint X) where
  p : EtaleFundamentalGroup ξ →ₜ* Gal K
  spec (γ : EtaleFundamentalGroup ξ) (σ : Gal K) : p γ = σ ↔ Above γ σ

/-- All finite nonabelian coefficient groups, with arbitrary continuous action.
For each class, require one global class realizing all local restrictions. -/
def CocycleDescent (P : Projection ξ) : Prop :=
  ∀ (A : Type 1) [Group A] [Finite A] (τ : Gal K →* MulAut A), IsLocallyConstant τ →
    ∀ c : EtaleFundamentalGroup ξ → A, IsLocallyConstant c →
      (∀ g h, c (g * h) = c g * τ (P.p g) (c h)) →
      ∃ d : Gal K → A, IsLocallyConstant d ∧
        (∀ σ ρ, d (σ * ρ) = d σ * τ σ (d ρ)) ∧
        ∀ v, ∃ x : A, ∀ σ, x * c ((loc v).toHom σ) = d (r v σ) * τ (r v σ) x

variable (P : Projection ξ)

theorem constant_of_cocycles (h : CocycleDescent loc P) : ConstantDescent loc := by
  intro Q _ _ q hq
  obtain ⟨d, hd, hm, hx⟩ := h Q 1 (IsLocallyConstant.const 1) q hq (map_mul q)
  change ∀ σ ρ, d (σ * ρ) = d σ * d ρ at hm
  let b : Gal K →* Q :=
    { toFun := d
      map_one' := by simpa only [one_mul, left_eq_mul] using hm 1 1
      map_mul' := hm }
  exact ⟨b, hd, hx⟩

theorem cocycles_of_matches (s : Section ξ) (hs : Matches loc s) : CocycleDescent loc P := by
  intro A _ _ τ _ c hc hm
  have hp (σ : Gal K) : P.p (s.toHom σ) = σ := (P.spec _ _).mpr (s.above σ)
  refine ⟨c ∘ s.toHom, hc.comp_continuous s.toHom.continuous_toFun, ?_, ?_⟩
  · intro σ ρ
    simp only [Function.comp_apply, map_mul, hm, hp]
  · intro v
    obtain ⟨δ, hδ, he⟩ := hs v
    refine ⟨c δ, fun σ => ?_⟩
    have e : δ * (loc v).toHom σ = s.toHom (r v σ) * δ := by
      apply Iso.ext
      ext Y y
      exact he σ Y y
    have h := congrArg c e
    rw [hm, hm, (P.spec _ _).mpr hδ, hp, map_one] at h
    exact h

private theorem lc_of_val {T B : Type*} [TopologicalSpace T] {U : B → Prop}
    (f : T → Subtype U) (hf : IsLocallyConstant fun t => (f t).val) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq] at hf ⊢
  exact fun x => (hf x).mono fun _ e => Subtype.ext e

private theorem twisted_lift (h : CocycleDescent loc P) (s : Section ξ)
    {Q : Type 1} [Group Q] [Finite Q] (q : EtaleFundamentalGroup ξ →* Q)
    (hq : IsLocallyConstant q) (hsur : Function.Surjective q) :
    ∃ b : Gal K →* Q, IsLocallyConstant b ∧
      (∀ σ, ∃ γ : EtaleFundamentalGroup ξ, Above γ σ ∧ q γ = b σ) ∧
      ∀ v, ∃ δ : EtaleFundamentalGroup ξ, Above δ 1 ∧
        ∀ σ, q δ * q ((loc v).toHom σ) = b (r v σ) * q δ := by
  let N := P.p.toMonoidHom.ker.map q
  have : N.Normal := (inferInstance : P.p.toMonoidHom.ker.Normal).map q hsur
  let a : Gal K →* Q := q.comp s.toHom.toMonoidHom
  have ha : IsLocallyConstant a := hq.comp_continuous s.toHom.continuous_toFun
  let τ : Gal K →* MulAut N := MulAut.conjNormal.comp a
  have ht : IsLocallyConstant τ := ha.comp (MulAut.conjNormal (H := N))
  have hp (σ : Gal K) : P.p (s.toHom σ) = σ := (P.spec _ _).mpr (s.above σ)
  let c (g : EtaleFundamentalGroup ξ) : N :=
    ⟨q g * (a (P.p g))⁻¹, g * (s.toHom (P.p g))⁻¹, by
      change P.p (g * (s.toHom (P.p g))⁻¹) = 1
      rw [map_mul, map_inv, hp, mul_inv_cancel], by rw [map_mul, map_inv]; rfl⟩
  have hc : IsLocallyConstant c :=
    lc_of_val c (hq.comp₂ (ha.comp_continuous P.p.continuous_toFun) fun y z => y * z⁻¹)
  have hm (g k : EtaleFundamentalGroup ξ) : c (g * k) = c g * τ (P.p g) (c k) := by
    apply Subtype.ext
    change q (g * k) * (a (P.p (g * k)))⁻¹ =
      q g * (a (P.p g))⁻¹ * (a (P.p g) * (q k * (a (P.p k))⁻¹) * (a (P.p g))⁻¹)
    rw [map_mul, map_mul, map_mul]
    group
  obtain ⟨d, hd, hmul, hx⟩ := h N τ ht c hc hm
  let b : Gal K →* Q :=
    { toFun := fun σ => (d σ).val * a σ
      map_one' := by
        have e := hmul 1 1
        simp only [one_mul, map_one, MulAut.one_apply, left_eq_mul] at e
        rw [e, map_one]; exact one_mul _
      map_mul' := fun σ ρ => by
        rw [hmul, map_mul]
        change (d σ).val * (a σ * (d ρ).val * (a σ)⁻¹) * (a σ * a ρ) =
          (d σ).val * a σ * ((d ρ).val * a ρ)
        group }
  refine ⟨b, hd.comp₂ ha (fun n z => n.val * z), ?_, ?_⟩
  · intro σ
    obtain ⟨δ, hδ, he⟩ := (d σ).property
    change P.p δ = 1 at hδ
    refine ⟨δ * s.toHom σ, (P.spec _ _).mp ?_, ?_⟩
    · rw [map_mul, hδ, hp, one_mul]
    · rw [map_mul, he]; rfl
  · intro v
    obtain ⟨x, he⟩ := hx v
    obtain ⟨δ, hδ, hqδ⟩ := x.property
    refine ⟨δ, (P.spec _ _).mp hδ, fun σ => ?_⟩
    have e := congrArg Subtype.val (he σ)
    change x.val * (q ((loc v).toHom σ) * (a (P.p ((loc v).toHom σ)))⁻¹) =
      (d (r v σ)).val * (a (r v σ) * x.val * (a (r v σ))⁻¹) at e
    rw [(P.spec _ _).mpr ((loc v).above σ), ← mul_assoc, ← mul_assoc,
      mul_left_inj, ← mul_assoc] at e
    rw [hqδ]
    exact e

theorem lifts_of_cocycles (h : CocycleDescent loc P) (s : Section ξ) :
    FiniteLifts loc := by
  intro Q _ _ q hq
  have hr : IsLocallyConstant q.rangeRestrict := lc_of_val q.rangeRestrict hq
  obtain ⟨b, hb, hg, hx⟩ :=
    twisted_lift loc P h s q.rangeRestrict hr q.rangeRestrict_surjective
  refine ⟨q.range.subtype.comp b, hb.comp Subtype.val, ?_, ?_⟩
  · intro σ
    obtain ⟨γ, hγ, he⟩ := hg σ
    exact ⟨γ, hγ, congrArg Subtype.val he⟩
  · intro v
    obtain ⟨δ, hδ, he⟩ := hx v
    exact ⟨δ, hδ, fun σ => congrArg Subtype.val (he σ)⟩

/-- Finite descent with nonconstant coefficients interpolates the prescribed
local sections up to geometric conjugation. -/
theorem cocycleDescent_iff_matches [NumberField K] (hC : Conclusion X) (hd : Detects r) :
    CocycleDescent loc P ↔ ∃ s : Section ξ, Matches loc s := by
  constructor
  · intro h
    obtain ⟨s⟩ := section_of_constantDescent loc hd (constant_of_cocycles loc P h) hC
    exact (finiteLifts_iff_matches loc hd).mp (lifts_of_cocycles loc P h s)
  · rintro ⟨s, hs⟩
    exact cocycles_of_matches loc P s hs

/-- Conditional finite descent for a given family of local sections.
Uniqueness of the rational point is asserted for the interpolating section. -/
theorem cocycleDescent_iff_point (hSC : SectionConjecture) [NumberField K]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (hd : Detects r) :
    CocycleDescent loc P ↔
      ∃ s : Section ξ, Matches loc s ∧ ∃! x : RatPoint X, s.IsSectionOfPoint x := by
  rw [cocycleDescent_iff_matches loc P (hSC K X hg) hd, ← passes_iff_matches loc hd]
  exact passes_iff_point loc hSC hg hd

/-- The section conjecture supplies a suitable projection as well as the
point statement. No separate existence hypothesis on the projection is needed. -/
theorem finite_descent (hSC : SectionConjecture) [NumberField K]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (hd : Detects r) :
    (∃ π : Projection ξ, CocycleDescent loc π) ↔
      ∃ s : Section ξ, Matches loc s ∧ ∃! x : RatPoint X, s.IsSectionOfPoint x := by
  constructor
  · rintro ⟨π, hπ⟩
    exact (cocycleDescent_iff_point loc π hSC hg hd).mp hπ
  · rintro ⟨s, hs, _⟩
    obtain ⟨p, _, hp⟩ := (hSC K X hg).projection ξ
    exact ⟨⟨p, hp⟩, cocycles_of_matches loc _ s hs⟩

end SectionDescent

#print axioms SectionDescent.constant_of_cocycles
#print axioms SectionDescent.cocycles_of_matches
#print axioms SectionDescent.lifts_of_cocycles
#print axioms SectionDescent.cocycleDescent_iff_matches
#print axioms SectionDescent.cocycleDescent_iff_point
#print axioms SectionDescent.finite_descent
#check @SectionDescent.finite_descent
