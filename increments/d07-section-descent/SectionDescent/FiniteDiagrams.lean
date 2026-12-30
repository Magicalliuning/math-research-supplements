import Mathlib
import SectionDescent.FiniteDescent

section

/-! Finiteness of the geometric fibre used by the section conjecture. -/

set_option autoImplicit false
noncomputable section
namespace SectionDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SectionsAndComplements

private theorem finite_splittings_affine {k : Type} [Field k] {R : CommRingCat}
    (p : Spec R ⟶ Spec (.of k)) [IsFinite p] :
    Finite {s : Spec (.of k) ⟶ Spec R // s ≫ p = 𝟙 _} := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective p
  let : Algebra k R := f.hom.toAlgebra
  have : Module.Finite k R := (IsFinite.SpecMap_iff f).mp inferInstance
  have he : Spec.algebraMap k k = 𝟙 (Spec (.of k)) := Spec.map_id _
  let e := Spec.homEquivAlgHom (R := k) (A := R) (B := k)
  exact Finite.of_injective
    (fun s : {s : Spec (.of k) ⟶ Spec R // s ≫ Spec.map f = 𝟙 _} =>
      e ⟨s.val, s.property.trans he.symm⟩)
    (fun _ _ h => by
      have heq := e.injective h
      have hv := congrArg Subtype.val heq
      exact Subtype.ext hv)

private theorem finite_splittings {k : Type} [Field k] {Z : Scheme}
    (p : Z ⟶ Spec (.of k)) [IsFinite p] :
    Finite {s : Spec (.of k) ⟶ Z // s ≫ p = 𝟙 _} := by
  have : IsAffine Z := isAffine_of_isAffineHom p
  let e := Z.isoSpec
  let t := e.inv ≫ p
  have : IsFinite t := by dsimp [t]; infer_instance
  have := finite_splittings_affine t
  let g : {s : Spec (.of k) ⟶ Z // s ≫ p = 𝟙 _} →
      {s : Spec (.of k) ⟶ _ // s ≫ t = 𝟙 _} :=
    fun s => ⟨s.val ≫ e.hom, by simp [t, s.property]⟩
  exact Finite.of_injective g fun _ _ h =>
    Subtype.ext ((cancel_mono e.hom).mp (congrArg Subtype.val h))

/-- Pull a finite cover back along the geometric point. Its fibre embeds in the
sections of this finite scheme over a field. No connectedness hypothesis is needed. -/
theorem finite_fibre {K : Type} [Field K] {X : Over (Spec (.of K))}
    (ξ : GeomPoint X) (Y : Cover X) : Finite ((fibre ξ).obj Y) := by
  have : IsFinite Y.obj.hom := Y.property.1
  let p := pullback.snd Y.obj.hom ξ.left
  have : IsFinite p := by dsimp [p]; infer_instance
  have := finite_splittings (k := AlgebraicClosure K) p
  let g : (fibre ξ).obj Y →
      {s : Spec (.of (AlgebraicClosure K)) ⟶ _ // s ≫ p = 𝟙 _} :=
    fun y => ⟨pullback.lift (pt y) (𝟙 _) (by rw [Category.id_comp]; exact Over.w y),
      pullback.lift_snd _ _ _⟩
  apply Finite.of_injective g
  intro y z h
  apply Over.OverMorphism.ext
  have he := congrArg (fun s => s.val ≫ pullback.fst Y.obj.hom ξ.left) h
  change pt y = pt z
  simpa only [g, pullback.lift_fst] using he

end SectionDescent

end
end

section

/-!
# Finitely many actions with prescribed local restrictions

The conjugates of the testing elements need only be dense. Two continuous actions
that are locally isomorphic there have the same kernel. Thus they factor through
one finite quotient, even when the topological group is not finitely generated.
-/
set_option autoImplicit false
namespace SectionDescent

variable {G B : Type*} [Group G] [TopologicalSpace G]

structure ActionLaws (a : G → B → B) : Prop where
  one (x : B) : a 1 x = x
  mul (g h : G) (x : B) : a (g * h) x = a g (a h x)
  cont (x : B) : @Continuous G B _ ⊥ (fun g => a g x)

theorem ActionLaws.trivial_conj {a : G → B → B} (ha : ActionLaws a) (g t : G) :
    a (t * g * t⁻¹) = id ↔ a g = id := by
  have aux (u v : G) (h : a u = id) : a (v * u * v⁻¹) = id := by
    funext x
    rw [ha.mul, ha.mul, h, id_eq, ← ha.mul, mul_inv_cancel, ha.one, id_eq]
  refine ⟨fun h => ?_, aux g t⟩
  have e := aux _ t⁻¹ h
  rw [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc,
    inv_mul_cancel, mul_one] at e
  exact e

theorem ActionLaws.eq_iff {a : G → B → B} (ha : ActionLaws a) (g h : G) :
    a g = a h ↔ a (h⁻¹ * g) = id := by
  constructor
  · intro e
    funext x
    rw [ha.mul, e, ← ha.mul, inv_mul_cancel, ha.one, id_eq]
  · intro e
    funext x
    have eq := congrArg (fun b : B => a h b) (congrFun e x)
    simpa only [← ha.mul, mul_inv_cancel_left, id_eq] using eq

variable [Finite B]

/-- Detection just on a dense set suffices for continuous permutation actions. -/
theorem same_kernel_of_dense {a b : G → B → B} (ha : ActionLaws a) (hb : ActionLaws b)
    (hd : Dense {g : G | a g = id ↔ b g = id}) (g : G) :
    a g = id ↔ b g = id := by
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := discreteTopology_bot B
  have hc : Continuous (fun t => (a t, b t)) :=
    (continuous_pi ha.cont).prodMk (continuous_pi hb.cont)
  have cl : IsClosed {t : G | a t = id ↔ b t = id} :=
    (isClosed_discrete {p : (B → B) × (B → B) | p.1 = id ↔ p.2 = id}).preimage hc
  exact cl.closure_subset (hd g)

/-- One action determines a finite quotient through which all candidates factor. -/
theorem finite_actions_of_dense (P : (G → B → B) → Prop)
    (laws : ∀ a, P a → ActionLaws a)
    (detect : ∀ a b, P a → P b → Dense {g : G | a g = id ↔ b g = id}) :
    Finite {a // P a} := by
  classical
  cases isEmpty_or_nonempty {a // P a} with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨⟨a, ha⟩⟩ := h
    let sample (v : Set.range a) : G := Classical.choose v.property
    have hs (v : Set.range a) : a (sample v) = v.val := Classical.choose_spec v.property
    let code (b : {b // P b}) (v : Set.range a) := b.val (sample v)
    have recover (b : {b // P b}) (g : G) :
        b.val g = code b ⟨a g, g, rfl⟩ := by
      change b.val g = b.val (sample ⟨a g, g, rfl⟩)
      apply ((laws _ b.property).eq_iff g _).mpr
      apply (same_kernel_of_dense (laws _ ha) (laws _ b.property)
        (detect _ _ ha b.property) _).mp
      exact ((laws _ ha).eq_iff _ _).mp (hs ⟨a g, g, rfl⟩).symm
    apply Finite.of_injective code
    intro b c e
    apply Subtype.ext
    funext g
    rw [recover b g, recover c g, e]

end SectionDescent

end

section

/-!
# Finite diagrams with prescribed local sections

For each finite set of finite étale covers, require continuous global actions on
those fibres and locally defined changes of coordinates. They need only commute
with arrows inside this diagram. Different diagrams may use unrelated choices.
-/

set_option autoImplicit false
noncomputable section
namespace SectionDescent
open CategoryTheory AlgebraicGeometry SectionsAndComplements

variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ξ : GeomPoint X}
variable {ι : Type*} {L : ι → Type} [∀ v, Field (L v)]
variable {r : ∀ v, Gal (L v) →ₜ* Gal K}

/-- A property of the restriction maps, stated separately from the section conjecture. -/
def Detects (r : ∀ v, Gal (L v) →ₜ* Gal K) : Prop :=
  Dense {g : Gal K | ∃ (v : ι) (σ : Gal (L v)) (t : Gal K), g = t * r v σ * t⁻¹}

abbrev Fib (ξ : GeomPoint X) (Y : Cover X) := (fibre ξ).obj Y

def OnConstants (ξ : GeomPoint X) (Y : Cover X) (a : Fib ξ Y → Fib ξ Y)
    (σ : Gal K) : Prop :=
  ∀ (y : Fib ξ Y) (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    (c : Y.obj.left ⟶ Spec (.of E)),
    c ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) = Y.obj.hom ≫ X.hom →
    pt (a y) ≫ c = spec σ ≫ pt y ≫ c

variable (loc : ∀ v, LocalSection X ξ (L v) (r v))

def Intertwines (Y : Cover X) (a : Gal K → Fib ξ Y → Fib ξ Y) (v : ι)
    (e : Equiv.Perm (Fib ξ Y)) : Prop :=
  ∀ (σ : Gal (L v)) (y : Fib ξ Y),
    e (((loc v).toHom σ).hom.app Y y) = a (r v σ) (e y)

def Admissible (Y : Cover X) (a : Gal K → Fib ξ Y → Fib ξ Y) : Prop :=
  ActionLaws a ∧
    ∀ v, ∃ e, Intertwines loc Y a v e

private theorem trivial_iff (Y : Cover X) (a : Gal K → Fib ξ Y → Fib ξ Y)
    (ha : Admissible loc Y a) (v : ι) (σ : Gal (L v)) :
    a (r v σ) = id ↔ ∀ y : Fib ξ Y, ((loc v).toHom σ).hom.app Y y = y := by
  obtain ⟨e, he⟩ := ha.2 v
  constructor
  · intro h y
    exact e.injective ((he σ y).trans (congrFun h (e y)))
  · intro h
    funext z
    obtain ⟨y, rfl⟩ := e.surjective z
    exact (he σ y).symm.trans (congrArg e (h y))

theorem finite_admissible (hd : Detects r) (Y : Cover X) :
    Finite {a // Admissible loc Y a} := by
  have : Finite (Fib ξ Y) := finite_fibre ξ Y
  apply finite_actions_of_dense _ (fun _ h => h.1)
  intro a b ha hb
  unfold Detects at hd
  refine Dense.mono ?_ hd
  rintro _ ⟨v, σ, t, rfl⟩
  exact (ha.1.trivial_conj _ _).trans (((trivial_iff loc Y a ha v σ).trans
    (trivial_iff loc Y b hb v σ).symm).trans (hb.1.trivial_conj _ _).symm)

/-- A test uses only the listed objects. All places refer to the same action
on each object. Neither actions nor local identifications are fixed between tests. -/
structure Diagram (D : Finset (Cover X)) where
  act (Y : D) : Gal K → Fib ξ Y.val → Fib ξ Y.val
  laws (Y : D) : ActionLaws (act Y)
  constants (Y : D) (σ : Gal K) : OnConstants ξ Y.val (act Y σ) σ
  nat (Y Z : D) (f : Y.val ⟶ Z.val) (σ : Gal K) (y : Fib ξ Y.val) :
    (fibre ξ).map f (act Y σ y) = act Z σ ((fibre ξ).map f y)
  tr (v : ι) (Y : D) : Equiv.Perm (Fib ξ Y.val)
  tr_const (v : ι) (Y : D) : OnConstants ξ Y.val (tr v Y) 1
  tr_nat (v : ι) (Y Z : D) (f : Y.val ⟶ Z.val) (y : Fib ξ Y.val) :
    (fibre ξ).map f (tr v Y y) = tr v Z ((fibre ξ).map f y)
  intertwine (v : ι) (Y : D) : Intertwines loc Y.val (act Y) v (tr v Y)

/-- The prescribed local sections must be transported by geometric automorphisms. -/
def Matches (s : Section ξ) : Prop :=
  ∀ v, ∃ δ : EtaleFundamentalGroup ξ, Above δ 1 ∧
    ∀ (σ : Gal (L v)) (Y : Cover X) (y : Fib ξ Y),
      δ.hom.app Y (((loc v).toHom σ).hom.app Y y) =
        (s.toHom (r v σ)).hom.app Y (δ.hom.app Y y)

def Passes : Prop := ∀ D : Finset (Cover X), Nonempty (Diagram loc D)

theorem passes_of_matches (s : Section ξ) (hs : Matches loc s) : Passes loc := by
  choose δ hc he using hs
  let a := toFiniteEtaleDescentDatum s
  intro D
  refine ⟨{
    act := fun Y => a.act Y.val
    laws := fun Y => ⟨a.act_one _, a.act_mul _, a.continuous_act _⟩
    constants := fun Y σ => a.above σ Y.val
    nat := fun _ _ f => a.natural f
    tr := fun v Y =>
      { toFun := fun y => (δ v).hom.app Y.val y
        invFun := fun y => (δ v).inv.app Y.val y
        left_inv := fun y => congrArg (fun f => f y) ((δ v).hom_inv_id_app Y.val)
        right_inv := fun y => congrArg (fun f => f y) ((δ v).inv_hom_id_app Y.val) }
    tr_const := fun v Y => hc v Y.val
    tr_nat := fun v _ _ f y => (congrArg (fun g => g y) ((δ v).hom.naturality f)).symm
    intertwine := fun v Y σ y => he v σ Y.val y
  }⟩

/-- The first selection fixes all actions. For any given finite diagram, the
selected actions still occur together in a larger successful test. -/
private theorem select_actions (hd : Detects r) (h : Passes loc) :
    ∃ d : FiniteEtaleDescentDatum X ξ, ∀ D : Finset (Cover X),
      ∃ (T : Finset (Cover X)) (hDT : D ⊆ T) (u : Diagram loc T),
        ∀ Y : D, d.act Y.val = u.act (Set.inclusion hDT Y) := by
  classical
  have : ∀ Y : Cover X, Finite {a // Admissible loc Y a} := finite_admissible loc hd
  let u (D) := Classical.choice (h D)
  let g (D : Finset (Cover X)) (Y : D) : {a // Admissible loc Y.val a} :=
    ⟨(u D).act Y, (u D).laws Y,
      fun v => ⟨(u D).tr v Y, (u D).intertwine v Y⟩⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype
    (β := fun Y => {a // Admissible loc Y a}) g
  have agree (D : Finset (Cover X)) :
      ∃ (T : Finset (Cover X)) (hDT : D ⊆ T),
        ∀ Y : D, (χ Y.val).val = (u T).act (Set.inclusion hDT Y) := by
    obtain ⟨T, hDT, hT⟩ := hχ D
    exact ⟨T, hDT, fun Y => congrArg Subtype.val (hT Y)⟩
  refine ⟨{
    act := fun Y => (χ Y).val
    act_one := fun Y => (χ Y).property.1.one
    act_mul := fun Y => (χ Y).property.1.mul
    natural := ?_
    continuous_act := fun Y => (χ Y).property.1.cont
    above := ?_
  }, ?_⟩
  · intro Y Z f σ y
    obtain ⟨T, hT, e⟩ := agree {Y, Z}
    have eY := e ⟨Y, by simp⟩
    have eZ := e ⟨Z, by simp⟩
    dsimp only at eY eZ
    rw [eY, eZ]
    exact (u T).nat ⟨Y, hT (by simp)⟩ ⟨Z, hT (by simp)⟩ f σ y
  · intro σ Y y E _ _ _ c hc
    obtain ⟨T, hT, e⟩ := agree {Y}
    have eY := e ⟨Y, by simp⟩
    dsimp only at eY
    rw [eY]
    exact (u T).constants ⟨Y, hT (by simp)⟩ σ y E c hc
  · intro D
    obtain ⟨T, hT, e⟩ := agree D
    exact ⟨T, hT, u T, e⟩

/-- Select the changes of coordinates separately at each place. This avoids any
finiteness assumption on the set of places or on their product of permutations. -/
theorem section_of_finite_diagrams (hd : Detects r) (h : Passes loc) :
    ∃ s : Section ξ, Matches loc s := by
  classical
  obtain ⟨d, hd'⟩ := select_actions loc hd h
  refine ⟨d.toSection, ?_⟩
  intro v
  have : ∀ Y : Cover X, Finite (Fib ξ Y) := finite_fibre ξ
  choose T hT u ha using hd'
  let g (D : Finset (Cover X)) (Y : D) : Equiv.Perm (Fib ξ Y.val) :=
    (u D).tr v (Set.inclusion (hT D) Y)
  obtain ⟨e, he⟩ := Finset.rado_selection_subtype (β := fun Y => Equiv.Perm (Fib ξ Y)) g
  have nat {Y Z : Cover X} (f : Y ⟶ Z) (y : Fib ξ Y) :
      (fibre ξ).map f (e Y y) = e Z ((fibre ξ).map f y) := by
    obtain ⟨D, hi, hD⟩ := he {Y, Z}
    have eY := hD ⟨Y, by simp⟩
    have eZ := hD ⟨Z, by simp⟩
    dsimp only at eY eZ
    rw [eY, eZ]
    exact (u D).tr_nat v ⟨Y, hT D (hi (by simp))⟩ ⟨Z, hT D (hi (by simp))⟩ f y
  have single (Y : Cover X) : OnConstants ξ Y (e Y) 1 ∧
      Intertwines loc Y (d.act Y) v (e Y) := by
    obtain ⟨D, hi, hD⟩ := he {Y}
    let yD := Set.inclusion hi (⟨Y, by simp⟩ : ({Y} : Finset (Cover X)))
    have eY := hD ⟨Y, by simp⟩
    have aY := ha D yD
    dsimp only [yD, Set.inclusion] at eY aY
    rw [eY, aY]
    exact ⟨(u D).tr_const v ⟨Y, hT D (hi (by simp))⟩,
      (u D).intertwine v ⟨Y, hT D (hi (by simp))⟩⟩
  let δ : EtaleFundamentalGroup ξ :=
    NatIso.ofComponents (fun Y => Equiv.toIso (e Y)) (by
      intro Y Z f
      ext y
      exact (nat f y).symm)
  exact ⟨δ, fun Y => (single Y).1, fun σ Y y => (single Y).2 σ y⟩

theorem passes_iff_matches (hd : Detects r) :
    Passes loc ↔ ∃ s : Section ξ, Matches loc s :=
  ⟨section_of_finite_diagrams loc hd, fun ⟨s, hs⟩ => passes_of_matches loc s hs⟩

/-- Assuming the number-field section conjecture, a successful family is
represented by a global section arising from a unique point for that section. -/
theorem passes_iff_point (hSC : SectionConjecture) [NumberField K]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (hd : Detects r) :
    Passes loc ↔ ∃ s : Section ξ, Matches loc s ∧ ∃! x : RatPoint X, s.IsSectionOfPoint x := by
  rw [passes_iff_matches loc hd]
  exact ⟨fun ⟨s, hs⟩ => ⟨s, hs, section_unique_ratPoint hSC K X hg ξ s⟩,
    fun ⟨s, hs, _⟩ => ⟨s, hs⟩⟩

/-- A curve with no rational point fails at a finite diagram for any prescribed
family of local sections with jointly detecting restriction maps. -/
theorem finite_obstruction (hSC : SectionConjecture) [NumberField K]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (hd : Detects r)
    (h0 : IsEmpty (RatPoint X)) :
    ∃ D : Finset (Cover X), IsEmpty (Diagram loc D) := by
  classical
  by_contra h
  have hp : Passes loc := by
    intro D
    by_contra hn
    exact h ⟨D, ⟨fun d => hn ⟨d⟩⟩⟩
  obtain ⟨s, _⟩ := section_of_finite_diagrams loc hd hp
  exact (no_section_of_no_ratPoint hSC K X hg h0 ξ).false s

end SectionDescent

end
end

section

/-!
# One finite group at a time

A homomorphism from the arithmetic fundamental group into a finite group
records a finite monodromy representation. A solution of this finite embedding
problem is an action of the absolute Galois group in the same finite group.
It must lift the prescribed projection and have a geometric conjugator at
each place. In particular, every test is allowed its own global homomorphism.
-/

set_option autoImplicit false
noncomputable section
namespace SectionDescent
open CategoryTheory AlgebraicGeometry SectionsAndComplements
variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ξ : GeomPoint X}
variable {ι : Type*} {L : ι → Type} [∀ v, Field (L v)]
variable {r : ∀ v, Gal (L v) →ₜ* Gal K}
variable (loc : ∀ v, LocalSection X ξ (L v) (r v))

/-- For every finite monodromy representation, solve the lifting problem
subject to the prescribed local sections, up to geometric conjugacy. -/
def FiniteLifts : Prop :=
  ∀ (Q : Type 1) [Group Q] [Finite Q] (q : EtaleFundamentalGroup ξ →* Q),
    IsLocallyConstant q →
    ∃ b : Gal K →* Q, IsLocallyConstant b ∧
      (∀ σ, ∃ γ : EtaleFundamentalGroup ξ, Above γ σ ∧ q γ = b σ) ∧
      ∀ v, ∃ δ : EtaleFundamentalGroup ξ, Above δ 1 ∧
        ∀ σ, q δ * q ((loc v).toHom σ) = b (r v σ) * q δ

private def rep (ξ : GeomPoint X) (D : Finset (Cover X)) :
    EtaleFundamentalGroup ξ →* (∀ Y : D, Equiv.Perm (Fib ξ Y.val)) where
  toFun γ Y :=
    { toFun := fun y => γ.hom.app Y.val y
      invFun := fun y => γ.inv.app Y.val y
      left_inv := fun y => congrArg (fun f => f y) (γ.hom_inv_id_app Y.val)
      right_inv := fun y => congrArg (fun f => f y) (γ.inv_hom_id_app Y.val) }
  map_one' := by funext Y; ext y; rfl
  map_mul' _ _ := by funext Y; ext y; rfl

private theorem rep_locallyConstant (ξ : GeomPoint X) (D : Finset (Cover X)) :
    IsLocallyConstant (rep ξ D) := by
  classical
  have : ∀ Y : Cover X, Finite (Fib ξ Y) := finite_fibre ξ
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro γ
  let U (Y : D) (y : Fib ξ Y.val) :=
    {δ : EtaleFundamentalGroup ξ | δ.hom.app Y.val y = γ.hom.app Y.val y}
  have he : rep ξ D ⁻¹' {rep ξ D γ} = ⋂ Y : D, ⋂ y, U Y y := by
    ext δ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, U, Set.mem_ofPred_eq]
    exact ⟨fun h Y y => DFunLike.congr_fun (congrFun h Y) y,
      fun h => funext fun Y => Equiv.ext (h Y)⟩
  rw [he]
  refine isOpen_iInter_of_finite fun Y => isOpen_iInter_of_finite fun y => ?_
  have hc : Continuous (id : EtaleFundamentalGroup ξ → EtaleFundamentalGroup ξ) := continuous_id
  rw [continuous_iInf_rng] at hc
  have hY := hc Y.val
  rw [continuous_iInf_rng] at hY
  have hy := hY y
  rw [continuous_induced_rng] at hy
  let : TopologicalSpace (Fib ξ Y.val) := ⊥
  let : DiscreteTopology (Fib ξ Y.val) := discreteTopology_bot _
  exact (isOpen_discrete {γ.hom.app Y.val y}).preimage hy

theorem passes_of_finiteLifts (h : FiniteLifts loc) : Passes loc := by
  classical
  intro D
  have : ∀ Y : Cover X, Finite (Fib ξ Y) := finite_fibre ξ
  obtain ⟨b, hb, hγ, hδ⟩ := h _ (rep ξ D) (rep_locallyConstant ξ D)
  choose γ hγa hγb using hγ
  choose δ hδa hδb using hδ
  have act (Y : D) (σ : Gal K) (y : Fib ξ Y.val) :
      b σ Y y = (γ σ).hom.app Y.val y :=
    DFunLike.congr_fun (congrFun (hγb σ).symm Y) y
  refine ⟨{
    act := fun Y σ y => b σ Y y
    laws := fun Y => ⟨fun y => ?_, fun σ τ y => ?_, fun y => ?_⟩
    constants := ?_
    nat := ?_
    tr := fun v Y => rep ξ D (δ v) Y
    tr_const := fun v Y => hδa v Y.val
    tr_nat := fun v _ _ f y => (congrArg (fun g => g y) ((δ v).hom.naturality f)).symm
    intertwine := fun v Y σ y => DFunLike.congr_fun (congrFun (hδb v σ) Y) y
  }⟩
  · rw [map_one]; rfl
  · rw [map_mul]; rfl
  · let : TopologicalSpace (Fib ξ Y.val) := ⊥
    exact (hb.comp (fun z => z Y y)).continuous
  · intro Y σ y E _ _ _ c hc
    dsimp only
    rw [act]
    exact hγa σ Y.val y E c hc
  · intro Y Z f σ y
    rw [act, act]
    exact (congrArg (fun g => g y) ((γ σ).hom.naturality f)).symm

theorem finiteLifts_of_matches (s : Section ξ) (hs : Matches loc s) :
    FiniteLifts loc := by
  intro Q _ _ q hq
  refine ⟨q.comp s.toHom.toMonoidHom, fun U => (hq U).preimage s.toHom.continuous_toFun,
    fun σ => ⟨_, s.above σ, rfl⟩, ?_⟩
  intro v
  obtain ⟨δ, ha, he⟩ := hs v
  refine ⟨δ, ha, fun σ => ?_⟩
  change q δ * q _ = q (s.toHom _) * q δ
  rw [← map_mul, ← map_mul]
  apply congrArg q
  apply Iso.ext
  ext Y y
  exact he σ Y y

theorem finiteLifts_iff_matches (hd : Detects r) :
    FiniteLifts loc ↔ ∃ s : Section ξ, Matches loc s :=
  ⟨fun h => section_of_finite_diagrams loc hd (passes_of_finiteLifts loc h),
    fun ⟨s, hs⟩ => finiteLifts_of_matches loc s hs⟩

theorem finiteLifts_iff_point (hSC : SectionConjecture) [NumberField K]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (hd : Detects r) :
    FiniteLifts loc ↔ ∃ s : Section ξ, Matches loc s ∧ ∃! x : RatPoint X, s.IsSectionOfPoint x := by
  rw [finiteLifts_iff_matches loc hd, ← passes_iff_matches loc hd]
  exact passes_iff_point loc hSC hg hd

end SectionDescent

end
end

section

/-!
# Correcting a projection

For an endomorphism which is conjugate to the identity elementwise on a
dense set, every open normal subgroup is its own inverse image. The induced
endomorphism of each finite quotient is injective and hence onto.
-/

set_option autoImplicit false
namespace SectionDescent
variable {G : Type*} [Group G] [TopologicalSpace G]

private theorem preserves_kernel {F : Type*} [Group F] (q : G →* F)
    (hq : IsLocallyConstant q) (φ : G →ₜ* G)
    (hd : Dense {x : G | ∃ y : G, φ x = y * x * y⁻¹}) (x : G) :
    q (φ x) = 1 ↔ q x = 1 := by
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := discreteTopology_bot _
  have hc : Continuous (fun g => (q (φ g), q g)) :=
    (hq.continuous.comp φ.continuous_toFun).prodMk hq.continuous
  have cl : IsClosed {g : G | q (φ g) = 1 ↔ q g = 1} :=
    (isClosed_discrete {p : F × F | p.1 = 1 ↔ p.2 = 1}).preimage hc
  apply cl.closure_subset
  refine closure_mono ?_ (hd x)
  rintro g ⟨y, h⟩
  change q (φ g) = 1 ↔ q g = 1
  rw [h, map_mul, map_mul, map_inv, mul_inv_eq_one]
  exact mul_eq_left

private theorem approx_surjective {F : Type*} [Group F] [Finite F]
    (q : G →* F) (hs : Function.Surjective q) (φ : G →ₜ* G)
    (h : ∀ x, q (φ x) = 1 ↔ q x = 1) (x : G) :
    ∃ y : G, q (φ y) = q x := by
  choose s he using hs
  let f (a : F) := q (φ (s a))
  have hi : Function.Injective f := by
    intro a b hab
    have h1 : q (φ ((s a)⁻¹ * s b)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one]
      exact hab
    have h2 := (h _).mp h1
    rwa [map_mul, map_inv, he, he, inv_mul_eq_one] at h2
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hi (q x)
  exact ⟨s a, ha⟩

variable [IsTopologicalGroup G]

private theorem locallyConstant_mk (N : OpenNormalSubgroup G) :
    IsLocallyConstant (QuotientGroup.mk' N.toSubgroup) := by
  have : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  exact (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk

variable [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

theorem bijective_of_dense_conjugacy (φ : G →ₜ* G)
    (hd : Dense {x : G | ∃ y : G, φ x = y * x * y⁻¹}) :
    Function.Bijective φ := by
  constructor
  · intro x y he
    by_contra h
    have hne : x⁻¹ * y ≠ 1 := mt inv_mul_eq_one.mp h
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      isOpen_compl_singleton (Set.mem_compl_singleton_iff.mpr (Ne.symm hne))
    have hk := (preserves_kernel _ (locallyConstant_mk N) φ hd (x⁻¹ * y)).mp
      (by rw [map_mul, map_inv, he, inv_mul_cancel, map_one])
    exact hN ((QuotientGroup.eq_one_iff _).mp hk) rfl
  · intro x
    by_contra hx
    let U : Set G := (fun g => x * g) ⁻¹' (Set.range φ)ᶜ
    have ho : IsOpen U := φ.continuous_toFun.isClosedMap.isClosed_range.isOpen_compl.preimage
      (continuous_const.mul continuous_id)
    have h1 : 1 ∈ U := by
      change x * 1 ∉ Set.range φ
      rw [mul_one]
      exact hx
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
    let q := QuotientGroup.mk' N.toSubgroup
    have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    obtain ⟨y, hy⟩ := approx_surjective q (QuotientGroup.mk'_surjective _) φ
      (preserves_kernel q (locallyConstant_mk N) φ hd) x
    have hker : q (x⁻¹ * φ y) = 1 := by rw [map_mul, map_inv, hy, inv_mul_cancel]
    have hbad : x * (x⁻¹ * φ y) ∉ Set.range φ := hN ((QuotientGroup.eq_one_iff _).mp hker)
    exact hbad ⟨y, (mul_inv_cancel_left x (φ y)).symm⟩

end SectionDescent

end

section

/-!
# Descent by finite constant groups in the fundamental group formulation

For every finite constant group Q, ask that each continuous monodromy map
q : π → Q pull back along the given local sections to restrictions of one
global homomorphism, up to conjugacy in Q. There is no lifting or projection
condition on this global homomorphism. This is the nonabelian H¹ test with
trivial coefficient action. See Harari and Stix, arXiv:1005.1302, §1.
-/

set_option autoImplicit false
noncomputable section
namespace SectionDescent
open CategoryTheory AlgebraicGeometry SectionsAndComplements
variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ξ : GeomPoint X}
variable {ι : Type*} {L : ι → Type} [∀ v, Field (L v)]
variable {r : ∀ v, Gal (L v) →ₜ* Gal K}
variable (loc : ∀ v, LocalSection X ξ (L v) (r v))

def ConstantDescent : Prop :=
  ∀ (Q : Type 1) [Group Q] [Finite Q] (q : EtaleFundamentalGroup ξ →* Q),
    IsLocallyConstant q →
    ∃ b : Gal K →* Q, IsLocallyConstant b ∧
      ∀ v, ∃ x : Q, ∀ σ, x * q ((loc v).toHom σ) = b (r v σ) * x

private def perm (γ : EtaleFundamentalGroup ξ) (Y : Cover X) : Equiv.Perm (Fib ξ Y) where
  toFun y := γ.hom.app Y y
  invFun y := γ.inv.app Y y
  left_inv y := congrArg (fun f => f y) (γ.hom_inv_id_app Y)
  right_inv y := congrArg (fun f => f y) (γ.inv_hom_id_app Y)

private theorem approximate (hc : ConstantDescent loc) (D : Finset (Cover X)) :
    ∃ γ : Gal K → EtaleFundamentalGroup ξ,
      (∀ Y : D, Admissible loc Y.val (fun σ y => (γ σ).hom.app Y.val y)) ∧
      ∀ v, ∃ δ : EtaleFundamentalGroup ξ, ∀ (Y : D) (σ : Gal (L v)) (y : Fib ξ Y.val),
        δ.hom.app Y.val (((loc v).toHom σ).hom.app Y.val y) =
          (γ (r v σ)).hom.app Y.val (δ.hom.app Y.val y) := by
  classical
  have : ∀ Y : Cover X, Finite (Fib ξ Y) := finite_fibre ξ
  let q := rep ξ D
  have hl : IsLocallyConstant q.rangeRestrict := by
    apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
    intro g
    have he : q.rangeRestrict ⁻¹' {q.rangeRestrict g} = q ⁻¹' {q g} := by
      ext x
      exact Subtype.ext_iff
    rw [he]
    exact rep_locallyConstant ξ D {q g}
  obtain ⟨b, hb, h⟩ := hc _ q.rangeRestrict hl
  have bg (σ) : ∃ γ, q γ = (b σ).val := (b σ).property
  choose γ hγ using bg
  choose x hx using h
  have xd (v) : ∃ δ, q δ = (x v).val := (x v).property
  choose δ hδ using xd
  have he (v : ι) (Y : D) (σ : Gal (L v)) (y : Fib ξ Y.val) :
      (δ v).hom.app Y.val (((loc v).toHom σ).hom.app Y.val y) =
        (γ (r v σ)).hom.app Y.val ((δ v).hom.app Y.val y) := by
    have e : (x v).val * q ((loc v).toHom σ) = (b (r v σ)).val * (x v).val :=
      congrArg Subtype.val (hx v σ)
    rw [← hδ v, ← hγ] at e
    exact DFunLike.congr_fun (congrFun e Y) y
  refine ⟨γ, fun Y => ⟨⟨?_, ?_, ?_⟩, fun v => ⟨perm (δ v) Y.val, he v Y⟩⟩,
    fun v => ⟨δ v, he v⟩⟩
  · intro y
    have e : q (γ 1) = 1 := by rw [hγ, map_one]; rfl
    exact DFunLike.congr_fun (congrFun e Y) y
  · intro σ τ y
    have e : q (γ (σ * τ)) = q (γ σ) * q (γ τ) := by rw [hγ, hγ, hγ, map_mul]; rfl
    exact DFunLike.congr_fun (congrFun e Y) y
  · intro y
    have e : (fun σ => (γ σ).hom.app Y.val y) = (fun σ => (b σ).val Y y) :=
      funext fun σ => DFunLike.congr_fun (congrFun (hγ σ) Y) y
    rw [e]
    let : TopologicalSpace (Fib ξ Y.val) := ⊥
    exact (hb.comp (fun z => z.val Y y)).continuous

/-- The first interpolation need only be a homomorphism. Its projection to
Gal K will be corrected in a separate step. -/
theorem hom_of_constantDescent (hd : Detects r) (hc : ConstantDescent loc) :
    ∃ u : Gal K →ₜ* EtaleFundamentalGroup ξ, ∀ v,
      ∃ δ : EtaleFundamentalGroup ξ, ∀ σ, δ * (loc v).toHom σ = u (r v σ) * δ := by
  classical
  have : ∀ Y : Cover X, Finite {a // Admissible loc Y a} := finite_admissible loc hd
  have : ∀ Y : Cover X, Finite (Fib ξ Y) := finite_fibre ξ
  choose γ hl hδ using approximate loc hc
  let f (D : Finset (Cover X)) (Y : D) : {a // Admissible loc Y.val a} :=
    ⟨_, hl D Y⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype
    (β := fun Y => {a // Admissible loc Y a}) f
  let a (Y : Cover X) := (χ Y).val
  have approx (D : Finset (Cover X)) : ∃ T : Finset (Cover X), D ⊆ T ∧
      ∀ Y : D, a Y.val = fun σ y => (γ T σ).hom.app Y.val y := by
    obtain ⟨T, hdT, he⟩ := hχ D
    exact ⟨T, hdT, fun Y => congrArg Subtype.val (he Y)⟩
  have nat {Y Z : Cover X} (g : Y ⟶ Z) (σ : Gal K) (y : Fib ξ Y) :
      (fibre ξ).map g (a Y σ y) = a Z σ ((fibre ξ).map g y) := by
    obtain ⟨T, _, he⟩ := approx {Y, Z}
    have ey := he ⟨Y, by simp⟩
    have ez := he ⟨Z, by simp⟩
    dsimp only at ey ez
    rw [ey, ez]
    exact (congrArg (fun t => t y) ((γ T σ).hom.naturality g)).symm
  let aut (σ : Gal K) : EtaleFundamentalGroup ξ :=
    { hom :=
        { app := fun Y => TypeCat.ofHom (a Y σ)
          naturality := fun _ _ g => by ext y; exact (nat g σ y).symm }
      inv :=
        { app := fun Y => TypeCat.ofHom (a Y σ⁻¹)
          naturality := fun _ _ g => by ext y; exact (nat g σ⁻¹ y).symm }
      hom_inv_id := by
        ext Y y
        exact ((χ Y).property.1.mul σ⁻¹ σ y).symm.trans
          (by rw [inv_mul_cancel]; exact (χ Y).property.1.one y)
      inv_hom_id := by
        ext Y y
        exact ((χ Y).property.1.mul σ σ⁻¹ y).symm.trans
          (by rw [mul_inv_cancel]; exact (χ Y).property.1.one y) }
  let u : Gal K →ₜ* EtaleFundamentalGroup ξ :=
    { toFun := aut
      map_one' := by apply Iso.ext; ext Y y; exact (χ Y).property.1.one y
      map_mul' := fun σ τ => by apply Iso.ext; ext Y y; exact (χ Y).property.1.mul σ τ y
      continuous_toFun := by
        rw [continuous_iInf_rng]
        intro Y
        rw [continuous_iInf_rng]
        intro y
        rw [continuous_induced_rng]
        exact (χ Y).property.1.cont y }
  refine ⟨u, fun v => ?_⟩
  choose T hi ha using approx
  choose δ he using (fun D => hδ (T D) v)
  obtain ⟨e, h⟩ := Finset.rado_selection
    (β := fun Y => Equiv.Perm (Fib ξ Y)) (fun D => perm (δ D))
  have ne {Y Z : Cover X} (g : Y ⟶ Z) (y : Fib ξ Y) :
      (fibre ξ).map g (e Y y) = e Z ((fibre ξ).map g y) := by
    obtain ⟨D, _, hD⟩ := h {Y, Z}
    rw [hD Y (by simp), hD Z (by simp)]
    exact (congrArg (fun t => t y) ((δ D).hom.naturality g)).symm
  let d : EtaleFundamentalGroup ξ :=
    NatIso.ofComponents (fun Y => Equiv.toIso (e Y)) (by
      intro Y Z g
      ext y
      exact (ne g y).symm)
  refine ⟨d, fun σ => ?_⟩
  apply Iso.ext
  ext Y y
  change e Y (((loc v).toHom σ).hom.app Y y) = a Y (r v σ) (e Y y)
  obtain ⟨D, hD, hE⟩ := h {Y}
  have hy : Y ∈ D := hD (by simp)
  have ey := ha D ⟨Y, hy⟩
  dsimp only at ey
  rw [hE Y (by simp), ey]
  exact he D ⟨Y, hi D hy⟩ σ y

/-- Dense local images make the projection an automorphism. Precomposing by
its inverse produces a section. No compatibility of the corrected section
with the originally prescribed local sections is asserted here. -/
theorem section_of_constantDescent [NumberField K] (hd : Detects r) (hc : ConstantDescent loc)
    (hC : Conclusion X) : Nonempty (Section ξ) := by
  obtain ⟨p, _, hp⟩ := hC.projection ξ
  obtain ⟨u, hu⟩ := hom_of_constantDescent loc hd hc
  let φ := p.comp u
  have dense : Dense {g : Gal K | ∃ t : Gal K, φ g = t * g * t⁻¹} := by
    unfold Detects at hd
    refine Dense.mono ?_ hd
    rintro _ ⟨v, σ, t, rfl⟩
    obtain ⟨δ, he⟩ := hu v
    have hh := congrArg p (he σ)
    rw [map_mul, map_mul, (hp _ _).mpr ((loc v).above σ)] at hh
    have e : φ (r v σ) = p δ * r v σ * (p δ)⁻¹ := (eq_mul_inv_iff_mul_eq.mpr hh.symm)
    refine ⟨φ t * p δ * t⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, e]
    group
  let a := MulEquiv.ofBijective φ.toMonoidHom (bijective_of_dense_conjugacy φ dense)
  let b : Gal K →ₜ* Gal K :=
    { a.symm.toMonoidHom with
      continuous_toFun := (Continuous.homeoOfEquivCompactToT2 (f := a.toEquiv)
        φ.continuous_toFun).continuous_invFun }
  exact ⟨⟨u.comp b, fun σ => (hp _ σ).mp (a.apply_symm_apply σ)⟩⟩

/-- Conditional existence from the finite constant group tests at a given
family of local sections. -/
theorem point_of_constantDescent (hSC : SectionConjecture) [NumberField K]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (hd : Detects r)
    (hc : ConstantDescent loc) : Nonempty (RatPoint X) :=
  (section_exists_iff_ratPoint_exists hSC K X hg ξ).mp
    (section_of_constantDescent loc hd hc (hSC K X hg))

theorem constantDescent_restrict (s : Section ξ) :
    ConstantDescent (r := r) (fun v => restrictLocal s (r v)) := by
  intro Q _ _ q hq
  refine ⟨q.comp s.toHom.toMonoidHom, fun U => (hq U).preimage s.toHom.continuous_toFun,
    fun v => ⟨1, fun σ => ?_⟩⟩
  rw [one_mul, mul_one]
  rfl

/-- The local sections are existentially quantified here. They need not be
chosen in advance and the forward implication works for every passing family. -/
theorem constantDescent_iff_point (hSC : SectionConjecture) [NumberField K]
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (ξ : GeomPoint X)
    (hd : Detects r) :
    (∃ ℓ : ∀ v, LocalSection X ξ (L v) (r v), ConstantDescent ℓ) ↔
      Nonempty (RatPoint X) := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    exact point_of_constantDescent ℓ hSC hg hd hℓ
  · intro hx
    obtain ⟨s⟩ := (section_exists_iff_ratPoint_exists hSC K X hg ξ).mpr hx
    exact ⟨_, constantDescent_restrict (r := r) s⟩

end SectionDescent

end
end


set_option autoImplicit false

open CategoryTheory AlgebraicGeometry SectionsAndComplements SectionDescent

example (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X)
    (hEmpty : IsEmpty (RatPoint X)) (ξ : GeomPoint X) :
    IsEmpty (Section ξ) := by
  exact SectionDescent.no_section_of_no_ratPoint hSC K X hg hEmpty ξ

example (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) :
    HasFiniteEtaleDescent X ↔ Nonempty (RatPoint X) := by
  exact SectionDescent.finiteEtaleDescent_complete_for_hyperbolic_curves hSC K X hg

example (hSC : SectionConjecture)
    (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (hg : 2 ≤ genus X) (ξ : GeomPoint X) (s : Section ξ) :
    ∃! x : RatPoint X, s.IsSectionOfPoint x := by
  exact SectionDescent.section_unique_ratPoint hSC K X hg ξ s

example (hSC : SectionConjecture)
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
  exact SectionDescent.hasse_principle_failure_explained_by_finite_descent hSC K X hg L res

#print axioms SectionDescent.finiteEtaleDescentDatum_equiv_section
#print axioms SectionDescent.section_exists_iff_ratPoint_exists
#print axioms SectionDescent.no_section_of_no_ratPoint
#print axioms SectionDescent.finiteEtaleDescent_complete_for_hyperbolic_curves
#print axioms SectionDescent.isEmpty_ratPoint_iff_not_hasFiniteEtaleDescent
#print axioms SectionDescent.section_unique_ratPoint
#print axioms SectionDescent.ratPoint_eq_of_isGeometricallyConjugate
#print axioms SectionDescent.exists_galois_fixed_point_of_cover_lift
#print axioms SectionDescent.hasse_principle_failure_explained_by_finite_descent
#print axioms SectionDescent.finite_fibre
#print axioms SectionDescent.finite_actions_of_dense
#print axioms SectionDescent.finite_admissible
#print axioms SectionDescent.section_of_finite_diagrams
#print axioms SectionDescent.passes_iff_matches
#print axioms SectionDescent.passes_iff_point
#print axioms SectionDescent.finite_obstruction
#print axioms SectionDescent.passes_of_finiteLifts
#print axioms SectionDescent.finiteLifts_of_matches
#print axioms SectionDescent.finiteLifts_iff_matches
#print axioms SectionDescent.finiteLifts_iff_point
#print axioms SectionDescent.bijective_of_dense_conjugacy
#print axioms SectionDescent.hom_of_constantDescent
#print axioms SectionDescent.section_of_constantDescent
#print axioms SectionDescent.point_of_constantDescent
#print axioms SectionDescent.constantDescent_restrict
#print axioms SectionDescent.constantDescent_iff_point
#check @SectionDescent.passes_iff_point
#check @SectionDescent.finiteLifts_iff_point
#check @SectionDescent.constantDescent_iff_point
