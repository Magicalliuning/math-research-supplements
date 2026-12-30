import Mathlib
import SectionDescent.Defs

/-!
# Global compatible actions and sections

The names in this file retain the D07 challenge vocabulary. In particular
`HasFiniteEtaleDescent` means a *single* global compatible system of actions.
It makes no assertion about points on twists or the adelic descent set.
The passage from separate finite diagrams is a further theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SectionDescent

open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements

variable {K : Type} [Field K]

structure FiniteEtaleDescentDatum (X : Over (Spec (.of K))) (ξ : GeomPoint X) where
  act : ∀ (Y : Cover X), Gal K → (fibre ξ).obj Y → (fibre ξ).obj Y
  act_one : ∀ (Y : Cover X) (y : (fibre ξ).obj Y), act Y 1 y = y
  act_mul : ∀ (Y : Cover X) (σ τ : Gal K) (y : (fibre ξ).obj Y),
    act Y (σ * τ) y = act Y σ (act Y τ y)
  natural : ∀ {Y Z : Cover X} (f : Y ⟶ Z) (σ : Gal K) (y : (fibre ξ).obj Y),
    (fibre ξ).map f (act Y σ y) = act Z σ ((fibre ξ).map f y)
  continuous_act : ∀ (Y : Cover X) (y : (fibre ξ).obj Y),
    @Continuous (Gal K) ((fibre ξ).obj Y) _ ⊥ (fun σ => act Y σ y)
  above : ∀ (σ : Gal K) (Y : Cover X) (y : (fibre ξ).obj Y)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (c : Y.obj.left ⟶ Spec (.of L)),
    c ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Y.obj.hom ≫ X.hom →
    pt (act Y σ y) ≫ c = spec σ ≫ pt y ≫ c

/-- Existence of a global compatible system based at some geometric point. -/
def HasFiniteEtaleDescent (X : Over (Spec (.of K))) : Prop :=
  ∃ ξ : GeomPoint X, Nonempty (FiniteEtaleDescentDatum X ξ)

structure LocalSection (X : Over (Spec (.of K))) (ξ : GeomPoint X)
    (L : Type) [Field L] (res : Gal L →ₜ* Gal K) where
  toHom : Gal L →ₜ* EtaleFundamentalGroup ξ
  above (σ : Gal L) : Above (toHom σ) (res σ)

def restrictLocal {X : Over (Spec (.of K))} {ξ : GeomPoint X}
    (s : Section ξ) {L : Type} [Field L] (res : Gal L →ₜ* Gal K) :
    LocalSection X ξ L res where
  toHom := s.toHom.comp res
  above σ := s.above (res σ)

def FiniteEtaleDescentDatum.toAut {X : Over (Spec (.of K))} {ξ : GeomPoint X}
    (d : FiniteEtaleDescentDatum X ξ) (σ : Gal K) : EtaleFundamentalGroup ξ where
  hom :=
    { app := fun Y => TypeCat.ofHom (fun y => d.act Y σ y)
      naturality := fun _ _ f => by
        ext y
        exact (d.natural f σ y).symm }
  inv :=
    { app := fun Y => TypeCat.ofHom (fun y => d.act Y σ⁻¹ y)
      naturality := fun _ _ f => by
        ext y
        exact (d.natural f σ⁻¹ y).symm }
  hom_inv_id := by
    ext Y y
    change d.act Y σ⁻¹ (d.act Y σ y) = y
    rw [← d.act_mul, inv_mul_cancel, d.act_one]
  inv_hom_id := by
    ext Y y
    change d.act Y σ (d.act Y σ⁻¹ y) = y
    rw [← d.act_mul, mul_inv_cancel, d.act_one]

def FiniteEtaleDescentDatum.toSection {X : Over (Spec (.of K))} {ξ : GeomPoint X}
    (d : FiniteEtaleDescentDatum X ξ) : Section ξ where
  toHom :=
    { toFun := d.toAut
      map_one' := by
        apply Iso.ext
        ext Y y
        exact d.act_one Y y
      map_mul' := fun σ τ => by
        apply Iso.ext
        ext Y y
        exact d.act_mul Y σ τ y
      continuous_toFun := by
        rw [continuous_iInf_rng]
        intro Y
        rw [continuous_iInf_rng]
        intro y
        rw [continuous_induced_rng]
        exact d.continuous_act Y y }
  above σ Y y L _ _ _ c hc := d.above σ Y y L c hc

def toFiniteEtaleDescentDatum {X : Over (Spec (.of K))} {ξ : GeomPoint X}
    (s : Section ξ) : FiniteEtaleDescentDatum X ξ where
  act Y σ y := (s.toHom σ).hom.app Y y
  act_one Y y := by
    rw [map_one]
    rfl
  act_mul Y σ τ y := by
    rw [map_mul]
    rfl
  natural {Y Z} f σ y := by
    have h := congrArg (fun φ => φ y) ((s.toHom σ).hom.naturality f)
    exact h.symm
  continuous_act Y y := by
    have hcont : Continuous s.toHom := s.toHom.continuous_toFun
    rw [continuous_iInf_rng] at hcont
    have h1 := hcont Y
    rw [continuous_iInf_rng] at h1
    have h2 := h1 y
    rw [continuous_induced_rng] at h2
    exact h2
  above σ Y y L _ _ _ c hc := s.above σ Y y L c hc

def finiteEtaleDescentDatum_equiv_section (X : Over (Spec (.of K))) (ξ : GeomPoint X) :
    FiniteEtaleDescentDatum X ξ ≃ Section ξ where
  toFun := FiniteEtaleDescentDatum.toSection
  invFun := toFiniteEtaleDescentDatum
  left_inv d := by
    cases d
    rfl
  right_inv s := by
    cases s with
    | mk toHom above =>
      simp only [FiniteEtaleDescentDatum.toSection, toFiniteEtaleDescentDatum]
      congr 1
      apply ContinuousMonoidHom.ext
      intro σ
      apply Iso.ext
      ext Y y
      rfl

theorem nonempty_section_iff_nonempty_ratPoint_of_conclusion {X : Over (Spec (.of K))}
    (hC : Conclusion X) (ξ : GeomPoint X) :
    Nonempty (Section ξ) ↔ Nonempty (RatPoint X) := by
  obtain ⟨e, -⟩ := hC.bijection ξ
  constructor
  · rintro ⟨s⟩
    exact ⟨e.symm (Quot.mk _ s)⟩
  · rintro ⟨x⟩
    exact Quot.inductionOn (e x) fun s => ⟨s⟩

theorem section_exists_iff_ratPoint_exists (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (ξ : GeomPoint X) :
    Nonempty (Section ξ) ↔ Nonempty (RatPoint X) :=
  nonempty_section_iff_nonempty_ratPoint_of_conclusion (hSC K X hg) ξ

theorem no_section_of_no_ratPoint (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X)
    (hEmpty : IsEmpty (RatPoint X)) (ξ : GeomPoint X) :
    IsEmpty (Section ξ) := by
  rw [← not_nonempty_iff] at hEmpty ⊢
  rwa [section_exists_iff_ratPoint_exists hSC K X hg ξ]

theorem finiteEtaleDescent_complete_for_hyperbolic_curves (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) :
    HasFiniteEtaleDescent X ↔ Nonempty (RatPoint X) := by
  have hC := hSC K X hg
  constructor
  · rintro ⟨ξ, ⟨d⟩⟩
    exact (nonempty_section_iff_nonempty_ratPoint_of_conclusion hC ξ).mp
      ⟨d.toSection⟩
  · intro hx
    obtain ⟨ξ⟩ := hC.basePoint
    obtain ⟨s⟩ := (nonempty_section_iff_nonempty_ratPoint_of_conclusion hC ξ).mpr hx
    exact ⟨ξ, ⟨toFiniteEtaleDescentDatum s⟩⟩

theorem isEmpty_ratPoint_iff_not_hasFiniteEtaleDescent (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) :
    IsEmpty (RatPoint X) ↔ ¬ HasFiniteEtaleDescent X := by
  rw [← not_nonempty_iff, finiteEtaleDescent_complete_for_hyperbolic_curves hSC K X hg]

theorem section_unique_ratPoint (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (ξ : GeomPoint X) (s : Section ξ) :
    ∃! x : RatPoint X, s.IsSectionOfPoint x := by
  obtain ⟨e, he⟩ := (hSC K X hg).bijection ξ
  refine ⟨e.symm (Quot.mk _ s), (he _ s).mp (e.apply_symm_apply _), ?_⟩
  intro y hy
  have h1 : e y = Quot.mk _ s := (he y s).mpr hy
  exact e.injective (h1.trans (e.apply_symm_apply _).symm)

theorem ratPoint_eq_of_isGeometricallyConjugate (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (ξ : GeomPoint X)
    {x₁ x₂ : RatPoint X} {s₁ s₂ : Section ξ}
    (h₁ : s₁.IsSectionOfPoint x₁) (h₂ : s₂.IsSectionOfPoint x₂)
    (hconj : s₁.IsGeometricallyConjugate s₂) :
    x₁ = x₂ := by
  obtain ⟨e, he⟩ := (hSC K X hg).bijection ξ
  apply e.injective
  rw [(he x₁ s₁).mpr h₁, (he x₂ s₂).mpr h₂]
  exact Quot.sound hconj

theorem exists_galois_fixed_point_of_cover_lift {X : Over (Spec (.of K))} {ξ : GeomPoint X}
    {x : RatPoint X} {s : Section ξ} (hs : s.IsSectionOfPoint x) (Y : Cover X)
    (y_rat : Spec (.of K) ⟶ Y.obj.left) (hy : y_rat ≫ Y.obj.hom = x.left) :
    ∃ y : (fibre ξ).obj Y, ∀ σ : Gal K, (s.toHom σ).hom.app Y y = y := by
  obtain ⟨p, -, hp⟩ := hs
  let baseMap : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  let y₀ : (fibre x.geometricPoint₂).obj Y :=
    Over.homMk (U := Over.mk x.geometricPoint₂.left) (V := Y.obj) (baseMap ≫ y_rat) (by
      change (baseMap ≫ y_rat) ≫ Y.obj.hom = baseMap ≫ x.left
      rw [Category.assoc, hy])
  refine ⟨p.hom.app Y y₀, fun σ => ?_⟩
  rw [hp σ Y y₀]
  congr 1
  apply Over.OverMorphism.ext
  change spec σ ≫ (baseMap ≫ y_rat) = baseMap ≫ y_rat
  rw [← Category.assoc]
  congr 1
  dsimp only [spec, baseMap]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext σ.commutes

theorem hasse_principle_failure_explained_by_finite_descent (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X)
    {ι : Type*} (L : ι → Type) [∀ v, Field (L v)]
    (res : ∀ v, Gal (L v) →ₜ* Gal K) :
    (Nonempty (RatPoint X) →
      ∃ (ξ : GeomPoint X),
        Nonempty (Section ξ) ∧
        Nonempty (FiniteEtaleDescentDatum X ξ) ∧
        ∀ v, Nonempty (LocalSection X ξ (L v) (res v))) ∧
    ((IsEmpty (RatPoint X) ∧
        ∀ (ξ : GeomPoint X) (v : ι), Nonempty (LocalSection X ξ (L v) (res v))) →
      ¬ HasFiniteEtaleDescent X ∧ ∀ ξ : GeomPoint X, IsEmpty (Section ξ)) := by
  constructor
  · intro hx
    have hC := hSC K X hg
    obtain ⟨ξ⟩ := hC.basePoint
    obtain ⟨s⟩ := (nonempty_section_iff_nonempty_ratPoint_of_conclusion hC ξ).mpr hx
    exact ⟨ξ, ⟨s⟩, ⟨toFiniteEtaleDescentDatum s⟩, fun v => ⟨restrictLocal s (res v)⟩⟩
  · rintro ⟨hEmpty, -⟩
    exact ⟨(isEmpty_ratPoint_iff_not_hasFiniteEtaleDescent hSC K X hg).mp hEmpty,
      fun ξ => no_section_of_no_ratPoint hSC K X hg hEmpty ξ⟩

end SectionDescent
