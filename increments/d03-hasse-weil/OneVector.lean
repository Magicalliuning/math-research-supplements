import Excess

/-!
# Entire continuation with one signed vector at each multiplicative place

There is no assumption on the inertia action at an additive place.
The global true-factor theorem is a premise throughout.
-/

namespace TwoPrime

open NumberField IsDedekindDomain FontaineMazurTheory FontaineMazurTheory.Elliptic

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem entire_of_lines (hw : HasseWeilWithTrueFactors)
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p ≠ q)
    (h₁ : SignedLine W p) (h₂ : SignedLine W q) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z := by
  obtain ⟨d, hd⟩ := tate_excess h₁
  obtain ⟨e, he⟩ := tate_excess h₂
  exact entire_of_excess hp.out hq.out hne (d.with_excess hd hw (euler_description W))
    (e.with_excess he hw (euler_description W))

/-- Covers arbitrary mixtures of good and additive reduction. -/
theorem entire_without_multiplicative (hw : HasseWeilWithTrueFactors)
    (h : ∀ v, ¬IsGood W v → factor W v = 1) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z :=
  entire_of_lines W hw (p := 2) (q := 3) (by decide)
    (line_without_multiplicative fun v _ => h v)
    (line_without_multiplicative fun v _ => h v)

/-- Having only good or additive reduction can be stated on the actual
minimal Weierstrass model in Mathlib. -/
theorem entire_good_or_additive (hw : HasseWeilWithTrueFactors)
    (h : ∀ v : HeightOneSpectrum (𝓞 K),
      let R := v.adicCompletionIntegers K
      let V := (W.baseChange (v.adicCompletion K)).minimal R
      ¬ V.HasMultiplicativeReduction R) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z := by
  apply entire_without_multiplicative W hw
  intro v hn
  let R := v.adicCompletionIntegers K
  let V := (W.baseChange (v.adicCompletion K)).minimal R
  have hm : ¬V.HasMultiplicativeReduction R := h v
  have hs : ¬V.HasSplitMultiplicativeReduction R := fun hs => hm hs.toHasMultiplicativeReduction
  by_cases hg : V.HasGoodReduction R
  · exfalso
    apply hn
    unfold IsGood traceAt factor WeierstrassCurve.localPolynomial
    simp only [R, V] at hg
    simp [hg, HasseWeilBridge.card_residueField_adicCompletionIntegers_eq_absNorm,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one]
  · unfold factor WeierstrassCurve.localPolynomial
    simp only [R, V] at hg hs hm
    simp [hg, hs, hm]

theorem lines_all_universes (hw : HasseWeilWithTrueFactors)
    (lines : ∀ (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic],
      ∃ (p q : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime), p ≠ q ∧ SignedLine E p ∧ SignedLine E q)
    {F : Type*} [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = E.LSeries z := by
  let f : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let k := f.fieldRange
  let e : F ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField f
  have : Module.Finite ℚ k := Module.Finite.equiv e.toLinearEquiv
  have : NumberField k := ⟨⟩
  rw [← transport e.toRingEquiv E]
  obtain ⟨p, q, hp, hq, hne, h₁, h₂⟩ := lines k (E.map e.toRingEquiv.toRingHom)
  exact entire_of_lines _ hw hne h₁ h₂

end TwoPrime

#print axioms TwoPrime.entire_of_lines
#print axioms TwoPrime.entire_without_multiplicative
#print axioms TwoPrime.entire_good_or_additive
#print axioms TwoPrime.lines_all_universes
