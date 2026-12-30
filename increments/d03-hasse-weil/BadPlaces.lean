import Universes

/-!
# Local hypotheses for entire continuation

A single prime above each bad place and a single Frobenius lift suffice.
On the inertia invariants only their dimension and a scalar action are used.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Matrix Polynomial Complex
open FontaineMazurTheory FontaineMazurTheory.Elliptic

theorem charpoly_scalar_on {k : Type} [Field k]
    {M : Matrix (Fin 2) (Fin 2) k} {U : Submodule k (Fin 2 → k)} {Q : k[X]}
    (h : HasCharpolyOn M U Q) (a : k) (ha : ∀ x ∈ U, M *ᵥ x = a • x) :
    Q = (X - C a) ^ Module.finrank k U := by
  obtain ⟨pres, rfl⟩ := h
  have he : M.mulVecLin.restrict pres = a • (1 : Module.End k U) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ha x x.property)
  rw [he]
  have e : (0 : Module.End k U) - (-a) • 1 = a • 1 := by
    apply LinearMap.ext
    intro x
    simp
  have hc := LinearMap.charpoly_sub_smul (0 : Module.End k U) (-a)
  rw [e, LinearMap.charpoly_zero] at hc
  simpa [sub_eq_add_neg] using hc

variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Ω" => AlgebraicClosure K
local notation "AutK" => Gal(Ω/K)

/-- For one Tate representation, require the reduction dimension and
signed scalar Frobenius on the dual inertia invariants only at bad places
away from the auxiliary prime. -/
def BadPlaces (W : WeierstrassCurve K) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ ρ : Gal(AlgebraicClosure K/K) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ],
    IsTateRep W ρ ∧
    ∀ v : Pl, (ℓ : 𝓞 K) ∉ v.asIdeal → ¬ IsGood W v →
      ∃ (U : Ideal (𝓞 Ω)) (g : AutK) (a : ℤ) (n : ℕ),
        U.IsMaximal ∧ U.LiesOver v.asIdeal ∧
        (∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm v.asIdeal ∈ U) ∧
        n ≤ 1 ∧ FontaineMazurTheory.Elliptic.factor W v = (1 - C a * X) ^ n ∧
        Module.finrank (PadicAlgCl ℓ) (fixedVectors (cohomology ρ) (U.inertia AutK)) = n ∧
        ∀ x ∈ fixedVectors (cohomology ρ) (U.inertia AutK),
          (cohomology ρ g⁻¹).val *ᵥ x = (a : PadicAlgCl ℓ) • x

theorem realizes_of_bad {W : WeierstrassCurve K} [W.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]
    (h : BadPlaces W ℓ) : RealizesAway ℓ (denominator W) := by
  obtain ⟨ρ, hr, bad⟩ := h
  obtain ⟨ι⟩ := exists_complex_map ℓ
  obtain ⟨S, hs⟩ := exists_bad (W := W) (ℓ := ℓ)
  let d : GoodData K ℓ (denominator W) :=
    ⟨ι, cohomology ρ, S, polynomial W, hr.continuous_cohomology,
      fun v hv => hr.polynomials (algebraMap ℚ (PadicAlgCl ℓ)) ((hs v).mp hv),
      fun v _ => isIntegral_polynomial W v,
      fun v hv e a ha => by
        simpa only [Nat.cast_one, ← Real.sqrt_eq_rpow] using
          ((hs v).mp hv).1.pure e a ha,
      fun v hv z => by
        rw [reverse_good W v ((hs v).mp hv).1, Polynomial.eval₂_map,
          Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (algebraMap ℤ ℂ)]
        rfl⟩
  apply d.realizes
  intro v hv away Q hQ z _
  have hbad : ¬IsGood W v := fun good => ((hs v).mpr ⟨good, away⟩) hv
  obtain ⟨U, g, a, n, hU, ho, hf, hn, hfac, hdim, hact⟩ := bad v away hbad
  have eq : Q = (X - C (a : PadicAlgCl ℓ)) ^ n := by
    rw [← hdim]
    exact charpoly_scalar_on (hQ U g hU ho hf) _ hact
  change (aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-z))
    (FontaineMazurTheory.Elliptic.factor W v))⁻¹ = _
  rw [hfac, eq]
  interval_cases n
  · simp
  · rw [pow_one, pow_one, Polynomial.map_sub, map_X, map_C, Polynomial.roots_X_sub_C]
    simp

theorem analytic_of_bad (hw : HasseWeilWithTrueFactors) (W : WeierstrassCurve K)
    [W.IsElliptic] (h₂ : BadPlaces W 2) (h₃ : BadPlaces W 3) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z :=
  analytic_of_true_factors hw W (euler_description W) (realizes_of_bad h₂) (realizes_of_bad h₃)

theorem analytic_everywhere_good (hw : HasseWeilWithTrueFactors)
    (W : WeierstrassCurve K) [W.IsElliptic] (h : ∀ v, IsGood W v) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z := by
  have good (ℓ : ℕ) [Fact ℓ.Prime] : BadPlaces W ℓ := by
    obtain ⟨ρ, hr⟩ := exists_isTateRep ℓ W
    exact ⟨ρ, hr, fun v _ hv => (hv (h v)).elim⟩
  exact analytic_of_bad hw W (good 2) (good 3)

theorem analytic_all_universes (hw : HasseWeilWithTrueFactors)
    (localData : ∀ (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
      [E.IsElliptic], BadPlaces E 2 ∧ BadPlaces E 3)
    {F : Type*} [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z := by
  let f : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let k := f.fieldRange
  let e : F ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField f
  have : Module.Finite ℚ k := Module.Finite.equiv e.toLinearEquiv
  have : NumberField k := ⟨⟩
  rw [← transport e.toRingEquiv W]
  obtain ⟨h₂, h₃⟩ := localData k (W.map e.toRingEquiv.toRingHom)
  exact analytic_of_bad hw _ h₂ h₃

end TwoPrime

#print axioms TwoPrime.charpoly_scalar_on
#print axioms TwoPrime.realizes_of_bad
#print axioms TwoPrime.analytic_everywhere_good
#print axioms TwoPrime.analytic_all_universes
