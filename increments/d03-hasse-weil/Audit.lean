import BadPlaces

/-!
# Endpoint type and dependency checks

HasseWeilWithTrueFactors is a premise. This file does not import
Reciprocity.FontaineMazur.Conclusions.Parameters.
-/

open TwoPrime NumberField IsDedekindDomain

example {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (z : ℂ) (hz : 3 / 2 < z.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      (Polynomial.aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-z))
        ((W.baseChange (v.adicCompletion K)).localPolynomial
          (v.adicCompletionIntegers K)))⁻¹) (W.LSeries z) :=
  euler_product W z hz

example (hw : FontaineMazurTheory.HasseWeilWithTrueFactors)
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s :=
  meromorphic_all_universes hw W

example (hw : FontaineMazurTheory.HasseWeilWithTrueFactors)
    (hb : ∀ (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F)
      [E.IsElliptic], BadPlaces E 2 ∧ BadPlaces E 3)
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s :=
  analytic_all_universes hw hb W

#check @TwoPrime.meromorphic_all_universes
#check @TwoPrime.analytic_all_universes

#print axioms FontaineMazurTheory.Elliptic.exists_isTateRep
#print axioms FontaineMazurTheory.Elliptic.IsTateRep.polynomials
#print axioms FontaineMazurTheory.Elliptic.IsGood.pure
#print axioms FontaineMazurTheory.Elliptic.norm_eigenvalue_le
#print axioms Map.localPolynomial_baseChange
#print axioms TotallyRealModularity.HasseBoundPowerSeries.hasProd_euler
#print axioms DirichletSeriesPositivity.ideal_summable
#print axioms TwoPrime.tate_data
#print axioms TwoPrime.euler_product
#print axioms TwoPrime.transport
#print axioms TwoPrime.meromorphic_all_universes
#print axioms TwoPrime.analytic_all_universes
