import Good

/-!
# Cyclotomic action of a residue Frobenius lift

The formula holds on the integral closure without choosing a p-adic
embedding. It includes inertia as the case q = 1.
-/

namespace TwoPrime

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "AutK" => Gal(Ω/K)

noncomputable def chi (K : Type) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] :
    Gal(AlgebraicClosure K/K) →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure K) ℓ).comp
    (MulSemiringAction.toRingAut Gal(AlgebraicClosure K/K) (AlgebraicClosure K))

omit [NumberField K] in
theorem chi_continuous (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (chi K ℓ) :=
  cyclotomicCharacter.continuous ℓ K Ω

theorem chi_power (ℓ : ℕ) [hp : Fact ℓ.Prime] (U : Ideal (𝓞 Ω)) [U.IsMaximal]
    (hu : (ℓ : 𝓞 Ω) ∉ U) (g : AutK) (q : ℕ)
    (hg : ∀ x : 𝓞 Ω, g • x - x ^ q ∈ U) : (chi K ℓ g).val = q := by
  have : NeZero ℓ := ⟨hp.out.ne_zero⟩
  have : CharZero (𝓞 Ω) := inferInstanceAs (CharZero (integralClosure ℤ Ω))
  let k := (𝓞 Ω) ⧸ U
  let π : 𝓞 Ω →+* k := Ideal.Quotient.mk U
  have hℓ : (ℓ : k) ≠ 0 := by
    rw [← map_natCast π]
    exact fun e => hu (Ideal.Quotient.eq_zero_iff_mem.mp e)
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hn : 0 < ℓ ^ n := pow_pos hp.out.pos _
  have : NeZero (ℓ ^ n) := ⟨hn.ne'⟩
  have : NeZero ((ℓ ^ n : ℕ) : k) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ⟩
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ n)
  let ζ : 𝓞 Ω := ⟨a, ha.isIntegral hn⟩
  have hz : IsPrimitiveRoot ζ (ℓ ^ n) :=
    (IsPrimitiveRoot.map_iff_of_injective (f := algebraMap (𝓞 Ω) Ω)
      (fun _ _ h => RingOfIntegers.ext h)).mp ha
  have hr : IsPrimitiveRoot (π ζ) (ℓ ^ n) := by
    apply isRoot_cyclotomic_iff.mp
    rw [← map_cyclotomic (ℓ ^ n) π]
    exact (isRoot_cyclotomic_iff.mpr hz).map
  let c := PadicInt.toZModPow n (chi K ℓ g).val
  have hc : g • ζ = ζ ^ c.val := by
    apply RingOfIntegers.ext
    exact cyclotomicCharacter.spec ℓ g.toRingEquiv a ha.pow_eq_one
  have eq : (π ζ) ^ c.val = (π ζ) ^ q := by
    rw [← map_pow, ← hc, ← map_pow, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hg ζ)
  rw [map_natCast]
  apply ZMod.val_injective
  apply hr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [ZMod.val_natCast]
  refine eq.trans ?_
  conv_lhs => rw [← Nat.mod_add_div q (ℓ ^ n)]
  rw [pow_add, pow_mul, hr.pow_eq_one, one_pow, mul_one]

theorem chi_inertia (ℓ : ℕ) [Fact ℓ.Prime] (U : Ideal (𝓞 Ω)) [U.IsMaximal]
    (hu : (ℓ : 𝓞 Ω) ∉ U) (g : AutK) (hg : g ∈ U.inertia AutK) :
    (chi K ℓ g).val = 1 := by
  simpa only [Nat.cast_one] using chi_power ℓ U hu g 1 (fun x => by rw [pow_one]; exact hg x)

end TwoPrime

#print axioms TwoPrime.chi_continuous
#print axioms TwoPrime.chi_power
#print axioms TwoPrime.chi_inertia
