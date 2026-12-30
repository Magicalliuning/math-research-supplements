import BadPlaces

/-!
# A single signed Frobenius eigenvector at multiplicative places

At the other bad places the local denominator is one. We allow the
Euler polynomial on inertia invariants to have extra reciprocal roots.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Matrix Polynomial Complex
open FontaineMazurTheory FontaineMazurTheory.Elliptic

/-- A single eigenvector in the invariant space gives a root, with
no restriction on the other eigenvalues or their multiplicities. -/
theorem root_of_line {k : Type} [Field k] {M : Matrix (Fin 2) (Fin 2) k}
    {U : Submodule k (Fin 2 → k)} {Q : k[X]} (h : HasCharpolyOn M U Q)
    {x : Fin 2 → k} (hx : x ∈ U) (hn : x ≠ 0) {a : k} (ha : M *ᵥ x = a • x)
    (ι : k →+* ℂ) : ι a ∈ (Q.map ι).roots := by
  obtain ⟨pres, rfl⟩ := h
  let A : Module.End k U := M.mulVecLin.restrict pres
  have hev : A.HasEigenvector a (⟨x, hx⟩ : U) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext ha),
      fun e => hn (congrArg Subtype.val e)⟩
  have he : A.charpoly.IsRoot a := (Module.End.hasEigenvalue_iff_isRoot_charpoly A a).mp
    (Module.End.hasEigenvalue_of_hasEigenvector hev)
  exact (Polynomial.mem_roots (A.charpoly_monic.map ι).ne_zero).mpr he.map

variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Ω" => AlgebraicClosure K
local notation "AutK" => Gal(Ω/K)

/-- No assumption at additive places. At a multiplicative place one
nonzero invariant vector with the prescribed sign suffices. -/
def SignedLine (W : WeierstrassCurve K) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ ρ : AutK →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ],
    IsTateRep W ρ ∧
    ∀ v : Pl, (ℓ : 𝓞 K) ∉ v.asIdeal → ¬ IsGood W v →
      ∀ a : ℤ, |a| = 1 → FontaineMazurTheory.Elliptic.factor W v = 1 - C a * X →
      ∃ (U : Ideal (𝓞 Ω)) (g : AutK) (x : Fin 2 → PadicAlgCl ℓ),
        U.IsMaximal ∧ U.LiesOver v.asIdeal ∧
        (∀ u : 𝓞 Ω, g • u - u ^ Ideal.absNorm v.asIdeal ∈ U) ∧
        x ∈ fixedVectors (cohomology ρ) (U.inertia AutK) ∧ x ≠ 0 ∧
        (cohomology ρ g⁻¹).val *ᵥ x = (a : PadicAlgCl ℓ) • x

variable {W : WeierstrassCurve K} {ℓ : ℕ} [Fact ℓ.Prime]

theorem line_of_bad (h : BadPlaces W ℓ) : SignedLine W ℓ := by
  obtain ⟨ρ, hr, bad⟩ := h
  refine ⟨ρ, hr, fun v hv hn a ha he => ?_⟩
  obtain ⟨U, g, b, n, hm, ho, hf, hle, eq, hd, hact⟩ := bad v hv hn
  have ec := congrArg (Polynomial.eval 1) (he.symm.trans eq)
  interval_cases n
  · simp at ec
    simp [ec] at ha
  · have hab : a = b := by
      simp at ec
      exact ec
    subst b
    have pos : 0 < Module.finrank (PadicAlgCl ℓ)
        (fixedVectors (cohomology ρ) (U.inertia AutK)) := hd.symm ▸ Nat.one_pos
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
    exact ⟨U, g, x.val, hm, ho, hf, x.property, fun e => hx (Subtype.ext e), hact x x.property⟩

theorem line_without_multiplicative [W.IsElliptic]
    (h : ∀ v : Pl, (ℓ : 𝓞 K) ∉ v.asIdeal → ¬ IsGood W v →
      FontaineMazurTheory.Elliptic.factor W v = 1) : SignedLine W ℓ := by
  obtain ⟨ρ, hr⟩ := exists_isTateRep ℓ W
  refine ⟨ρ, hr, fun v hv hn a ha he => ?_⟩
  have ec := congrArg (Polynomial.eval 1) (he.symm.trans (h v hv hn))
  simp at ec
  simp [ec] at ha

/-- Local divisibility as a multiset of unused reciprocal roots.
Only places in the exceptional set and away from ℓ need this comparison. -/
def GoodData.Excess {w : HeightOneSpectrum (𝓞 K) → ℂ → ℂ} (d : GoodData K ℓ w) : Prop :=
  ∀ v ∈ d.S, (ℓ : 𝓞 K) ∉ v.asIdeal → ∀ Q : (PadicAlgCl ℓ)[X], d.IsFactor v Q →
    ∃ M : Multiset ℂ, ∀ z : ℂ,
      (((Q.map d.ι).roots).map fun b => 1 - b * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)).prod =
        w v z * (M.map fun b => 1 - b * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)).prod

theorem tate_excess [W.IsElliptic] (h : SignedLine W ℓ) :
    ∃ d : GoodData K ℓ (denominator W), d.Excess := by
  obtain ⟨ρ, hr, line⟩ := h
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
  refine ⟨d, fun v hv away Q hQ => ?_⟩
  have hbad : ¬IsGood W v := fun good => ((hs v).mpr ⟨good, away⟩) hv
  have denom (s : ℂ) : denominator W v s =
      aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (FontaineMazurTheory.Elliptic.factor W v) :=
    rfl
  rcases eigenvalues_cases W v with good | ⟨a, ha, he, _⟩ | ⟨he, _⟩
  · exact (hbad good).elim
  · obtain ⟨U, g, x, hm, ho, hf, hx, hn, hact⟩ := line v away hbad a ha he
    have hm' : (a : ℂ) ∈ (Q.map d.ι).roots := by
      simpa only [map_intCast] using root_of_line (hQ U g hm ho hf) hx hn hact d.ι
    obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem hm'
    refine ⟨M, fun z => ?_⟩
    rw [hM, Multiset.map_cons, Multiset.prod_cons, denom, he]
    simp
  · exact ⟨(Q.map d.ι).roots, fun z => by rw [denom, he, map_one, one_mul]⟩

end TwoPrime

#print axioms TwoPrime.root_of_line
#print axioms TwoPrime.line_of_bad
#print axioms TwoPrime.line_without_multiplicative
#print axioms TwoPrime.tate_excess
