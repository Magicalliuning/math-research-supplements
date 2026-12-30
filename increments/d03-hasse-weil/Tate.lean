import Good
import Reciprocity.FontaineMazur.EllipticCurves.Purity

/-!
# A good system for the actual local polynomials of an elliptic curve

The cardinality argument follows the proof of exists_iota in the Apache-2.0
library constantterm/gln, Functoriality/SmallRank/HeckeAlgebras/Congruences/InducedPrime.
Only an abstract field embedding is needed.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Polynomial FontaineMazurTheory.Elliptic

open Cardinal in
theorem exists_complex_map (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p →+* ℂ) := by
  have upper : #ℚ_[p] ≤ 𝔠 := by
    refine (mk_quotient_le (s := CauSeq.equiv)).trans ((mk_subtype_le _).trans ?_)
    simp
  have lower : 𝔠 ≤ #(PadicAlgCl p) :=
    (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)
  have size : #(PadicAlgCl p) = 𝔠 :=
    le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
      (max_le upper aleph0_le_continuum)) lower
  have h : Nonempty (PadicAlgCl p ≃+* ℂ) :=
    IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le lower)
      (Cardinal.eq.mp (size.trans Cardinal.mk_complex.symm))
  exact h.map RingEquiv.toRingHom

variable {K : Type} [Field K] [NumberField K]
local notation "Place" => HeightOneSpectrum (𝓞 K)

/-- The denominator in terms of Mathlib's localPolynomial. -/
noncomputable def denominator (W : WeierstrassCurve K) (v : Place) (z : ℂ) : ℂ :=
  aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-z))
    ((W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K))

theorem denominator_diff (W : WeierstrassCurve K) (v : Place) :
    Differentiable ℂ (denominator W v) := by
  have hn : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  unfold denominator
  simp only [← Polynomial.eval_map_algebraMap]
  exact (Polynomial.differentiable _).comp (differentiable_id.neg.const_cpow (Or.inl hn))

theorem reflected_quadratic (a q : ℚ) :
    (X ^ 2 - C a * X + C q : ℚ[X]).reverse = 1 - C a * X + C q * X ^ 2 := by
  have h : (X ^ 2 - C a * X + C q : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [Polynomial.reverse, h, reflect_add, reflect_sub, reflect_monomial, reflect_C,
    reflect_C_mul, show reflect 2 (X : ℚ[X]) = X by
      simpa using (reflect_monomial 2 1 (R := ℚ) : reflect 2 (X ^ 1) = X ^ 1)]
  simp

theorem reverse_good (W : WeierstrassCurve K) (v : Place) (h : IsGood W v) :
    (polynomial W v).reverse = (factor W v).map (Int.castRingHom ℚ) := by
  rw [polynomial, h.reverse]
  conv_rhs => rw [show factor W v = _ from h]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_mul, map_C, map_X, Polynomial.map_one, reflected_quadratic]

/-- No hypothesis on a representation is needed to construct the data
outside the exceptional set. -/
theorem tate_data (W : WeierstrassCurve K) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (GoodData K ℓ (denominator W)) := by
  obtain ⟨ι⟩ := exists_complex_map ℓ
  obtain ⟨ρ, hr⟩ := exists_isTateRep ℓ W
  obtain ⟨S, hs⟩ := exists_bad (W := W) (ℓ := ℓ)
  refine ⟨⟨ι, cohomology ρ, S, polynomial W, hr.continuous_cohomology,
    fun v hv => hr.polynomials (algebraMap ℚ (PadicAlgCl ℓ)) ((hs v).mp hv),
    fun v _ => isIntegral_polynomial W v, ?_, ?_⟩⟩
  · intro v hv e a ha
    simpa only [Nat.cast_one, ← Real.sqrt_eq_rpow] using
      ((hs v).mp hv).1.pure e a ha
  · intro v hv z
    rw [reverse_good W v ((hs v).mp hv).1, Polynomial.eval₂_map,
      Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (algebraMap ℤ ℂ)]
    rfl

end TwoPrime

#print axioms TwoPrime.exists_complex_map
#print axioms TwoPrime.reverse_good
#print axioms TwoPrime.tate_data
