import ReductionLift
import Covariant

/-!
# Construction of the signed covariant line

Work over the valuation subring attached to a chosen residual Frobenius.
Prime-to-residue-characteristic torsion in the smooth reduction subgroup is
divisible by the auxiliary prime. A compatible division sequence in that
subgroup gives a nonzero Tate vector with the required local action.
-/

namespace TwoPrime

open WeierstrassCurve NumberField IsDedekindDomain IsLocalRing Map Matrix
open FontaineMazurTheory FontaineMazurTheory.Elliptic
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
local notation "Ω" => AlgebraicClosure K
local notation "AutK" => Gal(Ω/K)
local notation "Pl" => HeightOneSpectrum (𝓞 K)

omit [NumberField K] in
theorem integral_at_lift {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] {A : ValuationSubring (AlgebraicClosure K)} (above : IsOver (K := K) R A)
    (V : WeierstrassCurve R) :
    ((V.baseChange K).baseChange Ω).IsIntegral A.valuation.integer := by
  obtain ⟨f, _, he⟩ := local_inclusion above
  have e : (V.map f).baseChange Ω = (V.baseChange K).baseChange Ω := congrArg V.map he
  rw [← e]
  exact ⟨(V.map f).map (A.subtype.codRestrict A.valuation.integer A.valuation_le_one), rfl⟩

omit [NumberField K] in
theorem lift_lt_one {R : Type} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] [IsLocalRing R] {A : ValuationSubring (AlgebraicClosure K)} (above : IsOver (K := K) R A)
    (x : R) :
    A.valuation (algebraMap K Ω (algebraMap R K x)) < 1 ↔ residue R x = 0 := by
  obtain ⟨f, hf, he⟩ := local_inclusion above
  have e : algebraMap K Ω (algebraMap R K x) = (f x : Ω) :=
    (DFunLike.congr_fun he x).symm
  rw [e, ← A.valuation_lt_one_iff, ← residue_eq_zero_iff]
  exact not_iff_not.mp (show residue A (f x) ≠ 0 ↔ residue R x ≠ 0 by
    rw [residue_ne_zero_iff_isUnit, residue_ne_zero_iff_isUnit, isUnit_map_iff f])

theorem local_vector (v : Pl) (hl : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (V : WeierstrassCurve (v.valuation K).integer) [(V.baseChange K).IsElliptic]
    {ρ : AutK →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hr : IsTateRep (V.baseChange K) ρ)
    (a : ℤ) (ha : |a| = 1)
    (hΔ : (V.map (residue _)).Δ = 0)
    (he : lpoly (V.map (residue _)) = 1 - Polynomial.C a * Polynomial.X)
    (U : Ideal (𝓞 Ω)) (g : AutK) (hm : U.IsMaximal) (ho : U.LiesOver v.asIdeal)
    (hF : ∀ u : 𝓞 Ω, g • u - u ^ Ideal.absNorm v.asIdeal ∈ U) :
    ∃ x : Fin 2 → ℤ_[ℓ], x ≠ 0 ∧ (∀ τ ∈ U.inertia AutK, ρ τ *ᵥ x = x) ∧
      ρ g *ᵥ x = ((Ideal.absNorm v.asIdeal : ℤ_[ℓ]) * a) • x := by
  let R := (v.valuation K).integer
  let W := (V.baseChange K).baseChange Ω
  have hc : (V.map (residue R)).c₄ ≠ 0 := by
    intro h
    rw [lpoly_of_Δ_eq_zero hΔ, ite_eq_left h] at he
    have e := congrArg (Polynomial.eval 1) he
    simp at e
    have zero : a = 0 := by omega
    simp [zero] at ha
  obtain ⟨A, above, lt, inertia, power⟩ := exists_place v U
  have hInt := integral_at_lift above V
  have hℓ : A.valuation ℓ = 1 := by
    have hn : ¬A.valuation (algebraMap K Ω (algebraMap R K ℓ)) < 1 :=
      mt (lift_lt_one above (ℓ : R)).mp (by
        rw [_root_.map_natCast]
        exact mt (natCast_residue_eq_zero v ℓ).mp hl)
    have le : A.valuation ℓ ≤ 1 := by
      simp
    exact le.eq_of_not_lt (by simpa using hn)
  have bad : A.valuation W.Δ < 1 := by
    simp only [W, baseChange, map_Δ]
    apply (lift_lt_one above V.Δ).mpr
    simpa only [map_Δ] using hΔ
  have mult : ¬ A.valuation W.c₄ < 1 := by
    simp only [W, baseChange, map_c₄]
    exact mt (lift_lt_one above V.c₄).mp (by simpa only [map_c₄] using hc)
  obtain ⟨card, div⟩ := card_torsion_E₀ A.valuation W hℓ
  rw [ite_eq_left bad, ite_eq_right mult, pow_one] at card
  obtain ⟨t, h0, hn, ht⟩ := nonzero_tower card div
  have hmℓ (n : ℕ) : A.valuation (↑(ℓ ^ n : ℕ)) = 1 := by
    rw [Nat.cast_pow, _root_.map_pow, hℓ, one_pow]
  have htors (n : ℕ) : ℓ ^ n • (t n).val = 0 :=
    congrArg Subtype.val (tower_torsion h0 ht n)
  apply vector_of_tower hr U g _ a (t := fun n => (t n).val)
    (congrArg Subtype.val h0) (fun e => hn (Subtype.ext e)) (fun n => congrArg Subtype.val (ht n))
  · intro τ hτ n
    exact ptMap_eq_of_mem_E₀ (fun x => (A.valuation_le_one_iff x).symm)
      (actsAsPower_one.mp ((inertia τ).mpr hτ)) (hmℓ n) (t n).property (htors n)
  · intro n
    have pow : ActsAsPower A g (Nat.card (ResidueField R)) := by
      rw [card_residueField v]
      exact (power g _ (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)).mpr hF
    have e := frob_on_E₀ V above a ha hΔ he g pow _ (hmℓ n) (t n) (tower_torsion h0 ht n)
    rw [card_residueField v] at e
    exact e

theorem covariant_line (W : WeierstrassCurve K) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] :
    CovariantLine W ℓ := by
  obtain ⟨ρ, hr⟩ := exists_isTateRep ℓ W
  refine ⟨ρ, hr, fun v hl hn a ha he => ?_⟩
  obtain ⟨U, g, hm, ho, hf⟩ := lift_frobenius v
  obtain ⟨V, γ, model, _, eq, unit⟩ := exists_model W v
  have : (V.baseChange K).IsElliptic := by rw [← model]; infer_instance
  have hΔ : (V.map (residue _)).Δ = 0 := by
    rw [map_Δ]
    exact of_not_not fun ne => hn (unit.mpr ((residue_ne_zero_iff_isUnit _).mp ne))
  obtain ⟨x, hx, hi, hact⟩ := local_vector v hl V (hr.of_smul_eq model) a ha hΔ
    (eq.symm.trans he) U g hm ho hf
  exact ⟨U, g, x, hm, ho, hf, hx, hi, hact⟩

end TwoPrime

#print axioms TwoPrime.integral_at_lift
#print axioms TwoPrime.local_vector
#print axioms TwoPrime.covariant_line
