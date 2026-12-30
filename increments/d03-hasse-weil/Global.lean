import LocalLine

/-!
# Conditional Hasse–Weil continuation over arbitrary number fields

The only global premise is the original proposition defined by gln in
Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Statement.
This module does not import the proof of that proposition.
-/

namespace TwoPrime
open FontaineMazurTheory

theorem entire_of_global (hw : HasseWeilWithTrueFactors)
    {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3/2 < s.re → L s = W.LSeries s :=
  entire_of_covariant hw (p := 2) (q := 3) (by decide)
    (covariant_line W 2) (covariant_line W 3)

theorem entire_all_universes (hw : HasseWeilWithTrueFactors)
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3/2 < s.re → L s = W.LSeries s := by
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let k := f.fieldRange
  let e : K ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField f
  have : Module.Finite ℚ k := Module.Finite.equiv e.toLinearEquiv
  have : NumberField k := ⟨⟩
  rw [← transport e.toRingEquiv W]
  exact entire_of_global hw (W.map e.toRingEquiv.toRingHom)

theorem both_all_universes (hw : HasseWeilWithTrueFactors)
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ Meromorphic L ∧
      ∀ s : ℂ, 3/2 < s.re → L s = W.LSeries s := by
  obtain ⟨L, h, he⟩ := entire_all_universes hw W
  exact ⟨L, h, fun z => (h z).meromorphicAt, he⟩

end TwoPrime

#check @TwoPrime.entire_all_universes
#check @TwoPrime.both_all_universes
#print axioms TwoPrime.covariant_line
#print axioms TwoPrime.entire_of_global
#print axioms TwoPrime.entire_all_universes
#print axioms TwoPrime.both_all_universes
