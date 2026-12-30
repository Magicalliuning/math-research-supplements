import Universes
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.Statement
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction

/-!
# Meromorphic continuation via the shorter pure-representation route

The pure-representation statement permits arbitrary complex archimedean
shifts and unspecified local roots above every prime dividing a common
integer M. We only need the completed product away from these primes.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Polynomial Complex
open FontaineMazurTheory FontaineMazurTheory.Automorphy.HasseWeil

variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)

/-- Enlarge the exceptional set to the full inverse image of a finite
set of rational primes, including all primes over the discriminant and ℓ. -/
theorem cover_places (S : Finset Pl) {ℓ : ℕ} (hl : ℓ.Prime) :
    ∃ (M : ℕ) (T : Finset Pl), 0 < M ∧ ℓ ∣ M ∧ NumberField.discr K ∣ (M : ℤ) ∧
      S ⊆ T ∧ ∀ v, v ∈ T ↔ (M : 𝓞 K) ∈ v.asIdeal := by
  classical
  let q (v : Pl) := Ideal.absNorm v.asIdeal
  let D := (NumberField.discr K).natAbs
  let M := (ℓ * D) * ∏ v ∈ S, q v
  have hd : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hq (v : Pl) : 0 < q v :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  have hm : 0 < M := mul_pos (mul_pos hl.pos hd) (Finset.prod_pos fun v _ => hq v)
  have hm' : (M : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hf : {v : Pl | (M : 𝓞 K) ∈ v.asIdeal}.Finite := by
    simpa using Ideal.finite_factors (I := Ideal.span {(M : 𝓞 K)}) (by simpa using hm')
  refine ⟨M, hf.toFinset, hm, dvd_mul_of_dvd_left (dvd_mul_right ℓ D) _, ?_, ?_,
    fun v => by simp⟩
  · have h : D ∣ M := dvd_mul_of_dvd_left (dvd_mul_left D ℓ) _
    exact (Int.dvd_natAbs.mpr (dvd_refl (NumberField.discr K))).trans
      (Int.natCast_dvd_natCast.mpr h)
  · intro v hv
    apply hf.mem_toFinset.mpr
    have h : q v ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hv) _
    obtain ⟨a, e⟩ := h
    change (M : 𝓞 K) ∈ v.asIdeal
    rw [e, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ v.asIdeal.absNorm_mem

/-- The reciprocal of the entire completion multiplier is differentiable
even at the points at which Mathlib assigns zero to Gamma. -/
theorem multiplier_reciprocal (N : ℕ) (hn : 0 < N) (μ : Multiset ℂ) (M : ℕ)
    (bad : ℕ → Multiset ℂ) :
    Differentiable ℂ (fun s : ℂ =>
      ((N : ℂ) ^ (s/2) * gammaFactor μ s *
        (∏ p ∈ M.primeFactors, ((bad p).map fun a =>
          (1 - a * (p : ℂ)^(-s))⁻¹).prod))⁻¹) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : Differentiable ℂ (fun s : ℂ => (N : ℂ) ^ (-(s / 2))) :=
    (differentiable_id.div_const 2).neg.const_cpow (Or.inl hN)
  have hbad : Differentiable ℂ (fun s : ℂ => ∏ p ∈ M.primeFactors,
      ((bad p).map fun a => 1 - a * (p : ℂ)^(-s)).prod) :=
    .fun_finsetProd fun p hp => root_product_diff p
      (Nat.prime_of_mem_primeFactors hp).ne_zero (bad p)
  have hd := (hpow.mul (differentiable_invGamma μ)).mul hbad
  simp only [mul_inv, gammaFactor_eq, Multiset.prod_map_inv, Finset.prod_inv_distrib,
    inv_inv, Complex.cpow_neg] at hd ⊢
  exact hd

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
variable {w : HeightOneSpectrum (𝓞 K) → ℂ → ℂ}

/-- The partial product for any such system, with an explicit enlargement
of the omitted set. This does not use HasseWeilWithTrueFactors. -/
theorem GoodData.depleted_of_pure (d : GoodData K ℓ w) (hw : HasseWeilForPureRepresentations) :
    ∃ (T : Finset Pl) (G : ℂ → ℂ), d.S ⊆ T ∧ Differentiable ℂ G ∧
      ∀ z : ℂ, 3 / 2 < z.re →
        HasProd (fun v : {v // v ∉ T} => (w v.val z)⁻¹) (G z) := by
  obtain ⟨M, T, hm, hℓM, hdisc, hST, hT⟩ := cover_places d.S hℓ.out
  have outside (v : Pl) (hv : v ∉ T) : v ∉ d.S := fun h => hv (hST h)
  obtain ⟨m, N, μ, bad, ε, ξ, hN, _, _, hξ, hprod, _, hz, hodd, _⟩ :=
    hw K ℚ ℓ (algebraMap ℚ (PadicAlgCl ℓ)) (algebraMap ℚ ℂ) 1 2 d.ρ T d.P d.cont
      (fun v hv => d.unram v (outside v hv)) (fun v hv => d.integral v (outside v hv))
      (fun v hv => by
        simpa only [Nat.cast_one, ← Real.sqrt_eq_rpow] using d.pure v (outside v hv)) M hm hℓM hdisc hT
  have hm0 := hodd (⟨0, rfl⟩ : Odd 1)
  subst m
  let C (s : ℂ) := (N : ℂ) ^ (s/2) * gammaFactor μ s *
    (∏ p ∈ M.primeFactors, ((bad p).map fun a => (1 - a * (p : ℂ)^(-s))⁻¹).prod)
  let G (z : ℂ) := (C (z - 1/2))⁻¹ * ξ (z - 1/2)
  have hG : Differentiable ℂ G :=
    ((multiplier_reciprocal N hN.1 μ M bad).mul hξ).comp (differentiable_id.sub_const _)
  refine ⟨T, G, hST, hG, fun z hzr => ?_⟩
  let s := z - 1/2
  have hs : 1 < s.re := by
    simp only [s, sub_re, div_ofNat_re, one_re]
    linarith
  obtain ⟨y, hy, e⟩ := hprod s hs
  rw [pow_zero, one_mul] at e
  change ξ s = C s * y at e
  have nc : C s ≠ 0 := by
    intro h
    rw [h, zero_mul] at e
    linarith [hz s e]
  have hgy : G z = y := by
    change (C s)⁻¹ * ξ s = y
    rw [e, inv_mul_cancel_left₀ nc]
  rw [hgy]
  refine hy.congr_fun fun v => ?_
  have hv := outside v.val v.property
  obtain ⟨U, g, hu, ho, hf⟩ := lift_frobenius v.val
  have hc := (d.unram v.val hv U hu ho).2 g hf
  have hmon : (d.P v.val).Monic := by
    have h := (d.ρ g⁻¹).val.charpoly_monic
    rw [hc] at h
    exact Polynomial.monic_of_injective (algebraMap ℚ (PadicAlgCl ℓ)).injective h
  have hn : (Ideal.absNorm v.val.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.val.ne_bot)
  rw [d.compare v.val hv, reverse_local _ hmon _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn)),
    Multiset.prod_map_inv, show -(((1 : ℕ) : ℂ)/2) - s = -z by unfold s; push_cast; ring]

theorem meromorphic_of_pure (hw : HasseWeilForPureRepresentations) (W : WeierstrassCurve K)
    [W.IsElliptic] :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = W.LSeries s := by
  obtain ⟨d⟩ := tate_data W 2
  obtain ⟨T, G, _, dg, prod⟩ := d.depleted_of_pure hw
  have dt : Differentiable ℂ (fun z => ∏ v ∈ T, denominator W v z) :=
    .fun_finsetProd fun v _ => denominator_diff W v
  refine ⟨fun z => (∏ v ∈ T, denominator W v z)⁻¹ * G z,
    fun z => (dt.analyticAt z).meromorphicAt.inv.mul (dg.analyticAt z).meromorphicAt, ?_⟩
  intro z hz
  have h := ((T.hasProd (fun v => (denominator W v z)⁻¹)).mul_compl
    (prod z hz)).unique (euler_product W z hz)
  rw [Finset.prod_inv_distrib] at h
  exact h

theorem meromorphic_pure_all_universes (hw : HasseWeilForPureRepresentations)
    {F : Type*} [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = W.LSeries s := by
  let f : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let k := f.fieldRange
  let e : F ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField f
  have : Module.Finite ℚ k := Module.Finite.equiv e.toLinearEquiv
  have : NumberField k := ⟨⟩
  rw [← transport e.toRingEquiv W]
  exact meromorphic_of_pure hw (W.map e.toRingEquiv.toRingHom)

end TwoPrime

#check @TwoPrime.meromorphic_pure_all_universes
#print axioms TwoPrime.cover_places
#print axioms TwoPrime.multiplier_reciprocal
#print axioms TwoPrime.GoodData.depleted_of_pure
#print axioms TwoPrime.meromorphic_of_pure
#print axioms TwoPrime.meromorphic_pure_all_universes
