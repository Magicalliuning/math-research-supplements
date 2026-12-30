import Product
import AbelianVarieties.EllipticCurves.UnramifiedBaseChange

/-!
# Universe transfer for the conditional meromorphic result

This completes the earlier conditional transport via unramified base change.
The analytic input remains the global gln true-factor proposition.
-/

namespace TwoPrime

open NumberField IsDedekindDomain IsLocalRing HasseWeilBridge

theorem transport {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).LSeries = W.LSeries := by
  apply lSeries_map_ringEquiv e W
  intro v
  obtain ⟨fin, h⟩ := Map.localPolynomial_adicCompletion (K := K) v
  have h' := (Map.localPolynomial_adicCompletion (K := L) (equivSpectrum e v)).2 (W.map e.toRingHom)
  rw [h', h W]
  let : Algebra K L := e.toRingHom.toAlgebra
  have hw : W.map e.toRingHom = W.baseChange L := rfl
  rw [hw]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.valuation K).integer
  let f := equivValuationInteger e v
  have hp : Irreducible (f π) := (MulEquiv.irreducible_iff f).mpr hπ
  exact Map.localPolynomial_baseChange (K' := L) f.toRingHom
    (fun _ => rfl) hπ hp (fun x => ⟨f.symm x, by simp⟩) W

theorem meromorphic_all_universes (hw : FontaineMazurTheory.HasseWeilWithTrueFactors)
    {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = W.LSeries s := by
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let k := f.fieldRange
  let e : K ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField f
  have : Module.Finite ℚ k := Module.Finite.equiv e.toLinearEquiv
  have : NumberField k := ⟨⟩
  rw [← transport e.toRingEquiv W]
  exact meromorphic_of_global hw (W.map e.toRingEquiv.toRingHom)

end TwoPrime

#print axioms TwoPrime.transport
#print axioms TwoPrime.meromorphic_all_universes
