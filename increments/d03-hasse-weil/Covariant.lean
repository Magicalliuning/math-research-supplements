import Twist

/-!
# Using a signed cyclotomic line on the ordinary Tate module

No determinant comparison at bad reduction is needed. The cyclotomic
twist handles the shift from arithmetic to inverse Frobenius.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Matrix Polynomial
open FontaineMazurTheory FontaineMazurTheory.Elliptic

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "AutK" => Gal(Ω/K)
local notation "Pl" => HeightOneSpectrum (𝓞 K)

/-- The line must lie in the ordinary integral Tate representation.
Only a single lift at each multiplicative place must have the indicated action. -/
def CovariantLine (W : WeierstrassCurve K) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ ρ : AutK →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ], IsTateRep W ρ ∧
    ∀ v : Pl, (ℓ : 𝓞 K) ∉ v.asIdeal → ¬ IsGood W v →
      ∀ a : ℤ, |a| = 1 → FontaineMazurTheory.Elliptic.factor W v = 1 - C a * X →
      ∃ (U : Ideal (𝓞 Ω)) (g : AutK) (x : Fin 2 → ℤ_[ℓ]),
        U.IsMaximal ∧ U.LiesOver v.asIdeal ∧
        (∀ u : 𝓞 Ω, g • u - u ^ Ideal.absNorm v.asIdeal ∈ U) ∧
        x ≠ 0 ∧ (∀ τ ∈ U.inertia AutK, ρ τ *ᵥ x = x) ∧
        ρ g *ᵥ x = ((Ideal.absNorm v.asIdeal : ℤ_[ℓ]) * a) • x

theorem inverse_sign {k : Type} [Field k] {H : Type} [Group H]
    (ρ : H →* GL (Fin 2) k) (g : H) (x : Fin 2 → k) (a : ℤ)
    (ha : |a| = 1) (he : (ρ g).val *ᵥ x = (a : k) • x) :
    (ρ g⁻¹).val *ᵥ x = (a : k) • x := by
  have h2 : (a : k) * a = 1 := by
    have hs : a * a = 1 := by rw [← sq, ← sq_abs, ha, one_pow]
    rw [← Int.cast_mul, hs, Int.cast_one]
  have hx : x = (a : k) • ((ρ g).val *ᵥ x) := by rw [he, ← mul_smul, h2, one_smul]
  conv_lhs => rw [hx]
  rw [mulVec_smul, mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
    Units.val_one, one_mulVec]

theorem covariant_excess {W : WeierstrassCurve K} [W.IsElliptic] {ℓ : ℕ} [Fact ℓ.Prime]
    (h : CovariantLine W ℓ) : ∃ d : GoodData K ℓ (denominator W), d.Excess := by
  obtain ⟨ρ, hr, line⟩ := h
  obtain ⟨ι⟩ := exists_complex_map ℓ
  obtain ⟨S, hs⟩ := exists_bad (W := W) (ℓ := ℓ)
  let d : GoodData K ℓ (denominator W) :=
    ⟨ι, twist ρ, S, polynomial W, twist_continuous hr.continuous,
      fun v hv => twist_good hr ((hs v).mp hv).1 ((hs v).mp hv).2,
      fun v _ => isIntegral_polynomial W v,
      fun v hv e a ha => by
        simpa only [Nat.cast_one, ← Real.sqrt_eq_rpow] using
          ((hs v).mp hv).1.pure e a ha,
      fun v hv z => by
        rw [reverse_good W v ((hs v).mp hv).1, Polynomial.eval₂_map,
          Subsingleton.elim ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (algebraMap ℤ ℂ)]
        rfl⟩
  refine ⟨d, fun v hv away Q hQ => ?_⟩
  have hbad : ¬IsGood W v := fun good => ((hs v).mpr ⟨good, away⟩) hv
  have denom (s : ℂ) : denominator W v s =
      aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (FontaineMazurTheory.Elliptic.factor W v) :=
    rfl
  rcases eigenvalues_cases W v with good | ⟨a, ha, he, _⟩ | ⟨he, _⟩
  · exact (hbad good).elim
  · obtain ⟨U, g, x, hm, ho, hf, hn, hx, hact⟩ := line v away hbad a ha he
    have hu := outside_lies_over ho away
    let f := algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
    have hi : Function.Injective f :=
      (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp Subtype.val_injective
    have hne : f ∘ x ≠ 0 := by
      intro e
      apply hn
      funext i
      apply hi
      rw [Pi.zero_apply, map_zero]
      exact congrFun e i
    have hfix : f ∘ x ∈ fixedVectors (twist ρ) (U.inertia AutK) := by
      intro τ ht
      have e : ρ τ *ᵥ x = ((chi K ℓ τ).val * (↑(1 : ℤ) : ℤ_[ℓ])) • x := by
        rw [chi_inertia ℓ U hu τ ht, Int.cast_one, one_mul, one_smul, hx τ ht]
      simpa using twist_eigen (a := 1) e
    rw [← chi_power ℓ U hu g _ hf] at hact
    have hs' := inverse_sign (twist ρ) g (f ∘ x) a ha (twist_eigen (a := a) hact)
    have hm' : (a : ℂ) ∈ (Q.map d.ι).roots := by
      simpa only [map_intCast] using root_of_line (hQ U g hm ho hf) hfix hne hs' d.ι
    obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem hm'
    refine ⟨M, fun z => ?_⟩
    rw [hM, Multiset.map_cons, Multiset.prod_cons, denom, he]
    simp
  · exact ⟨(Q.map d.ι).roots, fun z => by rw [denom, he, map_one, one_mul]⟩

theorem entire_of_covariant {W : WeierstrassCurve K} [W.IsElliptic]
    (hw : HasseWeilWithTrueFactors)
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hne : p ≠ q)
    (h₁ : CovariantLine W p) (h₂ : CovariantLine W q) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z := by
  obtain ⟨d, hd⟩ := covariant_excess h₁
  obtain ⟨e, he⟩ := covariant_excess h₂
  exact entire_of_excess hp.out hq.out hne (d.with_excess hd hw (euler_description W))
    (e.with_excess he hw (euler_description W))

end TwoPrime

#print axioms TwoPrime.inverse_sign
#print axioms TwoPrime.covariant_excess
#print axioms TwoPrime.entire_of_covariant
