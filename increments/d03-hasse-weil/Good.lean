import TrueFactors

/-!
# Frobenius comparison outside the exceptional set

The construction of a Frobenius lift and the use of conjugation on the
invariants follow the arguments in constantterm/gln (Apache-2.0), files
Reciprocity/FontaineMazur/Automorphy/HasseWeil/EulerFactors/{Places,Mackey}.lean
and the action on integers in Reciprocity/FontaineMazur/Traces/Galois/Inertia.lean.
We work directly with Mathlib and the gln statement module.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Matrix Polynomial Complex FontaineMazurTheory
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F]
local notation "Place" => HeightOneSpectrum (𝓞 F)
local notation "Ω" => AlgebraicClosure F
local notation "AutF" => Gal(Ω/F)

/-- The Frobenius condition appearing in the global statement is nonvacuous. -/
theorem lift_frobenius (v : Place) :
    ∃ (U : Ideal (𝓞 Ω)) (g : AutF), U.IsMaximal ∧ U.LiesOver v.asIdeal ∧
      ∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm v.asIdeal ∈ U := by
  classical
  let : TopologicalSpace (𝓞 Ω) := ⊥
  let : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  let : ContinuousSMul AutF (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.mpr fun x =>
    Subgroup.isOpen_mono (fun _ h => RingOfIntegers.ext h)
      (stabilizer_isOpen_of_isIntegral (x : Ω))
  have : SMulCommClass AutF (𝓞 F) (𝓞 Ω) := by
    constructor
    intro g a x
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (fun b => b * (g • x)) (RingOfIntegers.ext (g.commutes (a : F)))
  let : Algebra.IsInvariant (𝓞 F) (𝓞 Ω) AutF := by
    constructor
    intro x h
    obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : Ω)).mpr
      (fun g => congrArg RingOfIntegers.val (h g))
    have hi : IsIntegral ℤ y := isIntegral_algebraMap_iff.mp
      (show IsIntegral ℤ (algebraMap F Ω y) by rw [e]; exact x.isIntegral_coe)
    exact ⟨⟨y, hi⟩, RingOfIntegers.ext e⟩
  obtain ⟨U, hu, hov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 Ω) v.asIdeal
  let := Ideal.Quotient.field U
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨g, h⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := AutF) v.asIdeal U
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 Ω ⧸ U))
  refine ⟨U, g.val, hu, hov, fun x => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow]
  exact (DFunLike.congr_fun h (Ideal.Quotient.mk U x)).trans
    (congrArg (Ideal.Quotient.mk U x ^ ·) Fintype.card_eq_nat_card)

/-- Reverse evaluation retains all multiplicities. -/
theorem reverse_local (P : ℚ[X]) (hp : P.Monic) (j : ℚ →+* ℂ) {x : ℂ} (hx : x ≠ 0) :
    P.reverse.eval₂ j x = ((P.map j).roots.map fun a => 1 - a * x).prod := by
  let := invertibleOfNonzero hx
  rw [← Polynomial.eval₂_reflect_mul_pow j x _ _ (Polynomial.reverse_natDegree_le P),
    Polynomial.reverse, Polynomial.reflect_reflect, ← Polynomial.eval_map, invOf_eq_inv,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hp.map j)]
  have hc : (P.map j).roots.card = P.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map_eq_of_injective j.injective]
  rw [← hc]
  generalize (P.map j).roots = M
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ,
      Multiset.map_cons, Multiset.prod_cons, ← ih]
    have he : (x⁻¹ - a) * x = 1 - a * x := by rw [sub_mul, inv_mul_cancel₀ hx]
    rw [← he]
    ring

variable {ℓ : ℕ} [Fact ℓ.Prime]
local notation "L" => PadicAlgCl ℓ

/-- Pure good-place information, with no constraint on the finitely many
exceptional places. -/
structure GoodData (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]
    (w : HeightOneSpectrum (𝓞 F) → ℂ → ℂ) where
  ι : PadicAlgCl ℓ →+* ℂ
  ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ)
  S : Finset (HeightOneSpectrum (𝓞 F))
  P : HeightOneSpectrum (𝓞 F) → ℚ[X]
  cont : Continuous ρ
  unram : ∀ v ∉ S, ∀ U : Ideal (𝓞 (AlgebraicClosure F)), U.IsMaximal → U.LiesOver v.asIdeal →
    (∀ g ∈ U.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
    ∀ g : Gal(AlgebraicClosure F/F),
      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ U) →
      (ρ g⁻¹).val.charpoly = (P v).map (algebraMap ℚ (PadicAlgCl ℓ))
  integral : ∀ v ∉ S, ∀ n, IsIntegral ℤ ((P v).coeff n)
  pure : ∀ v ∉ S, ∀ e : ℚ →+* ℂ, ∀ a ∈ ((P v).map e).roots,
    ‖a‖ = Real.sqrt (Ideal.absNorm v.asIdeal)
  compare : ∀ v ∉ S, ∀ z : ℂ,
    w v z = (P v).reverse.eval₂ (algebraMap ℚ ℂ) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-z))

variable {w : HeightOneSpectrum (𝓞 F) → ℂ → ℂ}

def GoodData.IsFactor (d : GoodData F ℓ w) (v : Place) (Q : L[X]) : Prop :=
  ∀ (U : Ideal (𝓞 Ω)) (g : AutF), U.IsMaximal → U.LiesOver v.asIdeal →
    (∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm v.asIdeal ∈ U) →
    HasCharpolyOn (d.ρ g⁻¹).val (fixedVectors d.ρ (U.inertia AutF)) Q

theorem GoodData.eq_at_good (d : GoodData F ℓ w) (v : Place) (hv : v ∉ d.S)
    (Q : L[X]) (hQ : d.IsFactor v Q) :
    Q = (d.P v).map (algebraMap ℚ L) := by
  obtain ⟨U, g, hm, ho, hf⟩ := lift_frobenius v
  obtain ⟨hu, hc⟩ := d.unram v hv U hm ho
  have ht : fixedVectors d.ρ (U.inertia AutF) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x σ hσ
    simp [hu σ hσ]
  obtain ⟨pres, rfl⟩ := hQ U g hm ho hf
  rw [← (LinearEquiv.ofTop _ ht).charpoly_conj, ← hc g hf, ← charpoly_mulVecLin]
  rfl

theorem GoodData.factor_at_good (d : GoodData F ℓ w) (v : Place) (hv : v ∉ d.S)
    (Q : L[X]) (hQ : d.IsFactor v Q) (z : ℂ) :
    (w v z)⁻¹ = ((Q.map d.ι).roots.map fun a =>
      (1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹).prod := by
  obtain ⟨U, g, hm, ho, hf⟩ := lift_frobenius v
  have hc := (d.unram v hv U hm ho).2 g hf
  have hmon : (d.P v).Monic := by
    have h := (d.ρ g⁻¹).val.charpoly_monic
    rw [hc] at h
    exact Polynomial.monic_of_injective (algebraMap ℚ L).injective h
  have hn : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  rw [d.compare v hv, d.eq_at_good v hv Q hQ, Polynomial.map_map,
    Subsingleton.elim (d.ι.comp (algebraMap ℚ L)) (algebraMap ℚ ℂ), Multiset.prod_map_inv,
    reverse_local _ hmon _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))]

/-- The only remaining comparisons are on S away from ℓ. -/
def GoodData.Exceptional (d : GoodData F ℓ w) : Prop :=
  ∀ v ∈ d.S, (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ Q : L[X], d.IsFactor v Q →
    ∀ z : ℂ, 3/2 < z.re → (w v z)⁻¹ = ((Q.map d.ι).roots.map fun a =>
      (1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹).prod

theorem GoodData.realizes (d : GoodData F ℓ w) (h : d.Exceptional) :
    RealizesAway ℓ w := by
  refine ⟨d.ι, d.ρ, d.S, d.P, d.cont, d.unram, d.integral, d.pure, fun v hv Q hQ z hz => ?_⟩
  by_cases hs : v ∈ d.S
  · exact h v hs hv Q hQ z hz
  · exact d.factor_at_good v hs Q hQ z

end TwoPrime

#print axioms TwoPrime.lift_frobenius
#print axioms TwoPrime.reverse_local
#print axioms TwoPrime.GoodData.factor_at_good
#print axioms TwoPrime.GoodData.realizes
