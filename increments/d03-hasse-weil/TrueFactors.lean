import Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Statement
import TwoPrime

/-!
# From the true-factor statement to elliptic continuation

The imported gln file contains the statement only. The global theorem and
the arithmetic comparison for each curve are explicit hypotheses.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Matrix Polynomial Complex FontaineMazurTheory

variable {F : Type} [Field F] [NumberField F]
local notation "Place" => HeightOneSpectrum (𝓞 F)

theorem norm_above_prime {p : ℕ} (hp : p.Prime) (v : Place) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ n : ℕ, 0 < n ∧ Ideal.absNorm v.asIdeal = p ^ n := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨q, n, hn, _, hq, e⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hv)
  rw [e, Ideal.absNorm_span_natCast] at hd
  have hqp := hq.dvd_of_dvd_pow ((dvd_pow_self q hn.ne').trans hd)
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  exact ⟨n, hn, by rw [e, eq]⟩

theorem power_coordinate {p n : ℕ} (hp : p.Prime) (z : ℂ) :
    ((↑(p ^ n : ℕ)) : ℂ) ^ (-z) =
      exp ((n : ℂ) * (-z * (Real.log p : ℂ))) := by
  have h : (p ^ n : ℕ) ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr h), ← ofReal_natCast,
    ← ofReal_log (Nat.cast_nonneg _), Nat.cast_pow, Real.log_pow]
  push_cast
  congr 1
  ring

theorem root_bound {p n : ℕ} (hp : p.Prime) :
    Real.sqrt (↑(p ^ n : ℕ)) = Real.exp ((n : ℝ) * Real.log p / 2) := by
  have h : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (pow_pos h n), Real.log_pow]
  congr 1
  ring

/-- A comparison of finite Euler factors on the convergence half-plane.
The factors are denominators, with a zero root allowed at bad places. -/
def EulerDescription (W : WeierstrassCurve F) (w : Place → ℂ → ℂ) : Prop :=
  (∀ v, ∃ a b : ℂ, ‖a‖ ≤ Real.sqrt (Ideal.absNorm v.asIdeal) ∧
    ‖b‖ ≤ Real.sqrt (Ideal.absNorm v.asIdeal) ∧ ∀ z : ℂ,
      w v z = (1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) *
        (1 - b * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))) ∧
  ∀ z : ℂ, 3/2 < z.re → HasProd (fun v => (w v z)⁻¹) (W.LSeries z)

/-- Arithmetic hypotheses only. At every v away from ℓ the characteristic
polynomial on the inertia invariants must match the curve, even for bad
reduction. No completion or continuation is part of this definition. -/
def RealizesAway (ℓ : ℕ) [Fact ℓ.Prime] (w : Place → ℂ → ℂ) : Prop :=
  ∃ (ι : PadicAlgCl ℓ →+* ℂ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (PadicAlgCl ℓ))
    (S : Finset Place) (P : Place → ℚ[X]),
    Continuous ρ ∧
    (∀ v ∉ S, ∀ U : Ideal (𝓞 (AlgebraicClosure F)), U.IsMaximal → U.LiesOver v.asIdeal →
      (∀ g ∈ U.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
      ∀ g : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ U) →
        (ρ g⁻¹).val.charpoly = (P v).map (algebraMap ℚ (PadicAlgCl ℓ))) ∧
    (∀ v ∉ S, ∀ n, IsIntegral ℤ ((P v).coeff n)) ∧
    (∀ v ∉ S, ∀ e : ℚ →+* ℂ, ∀ a ∈ ((P v).map e).roots,
      ‖a‖ = Real.sqrt (Ideal.absNorm v.asIdeal)) ∧
    ∀ (v : Place), (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ Q : (PadicAlgCl ℓ)[X],
      (∀ (U : Ideal (𝓞 (AlgebraicClosure F))) (g : Gal(AlgebraicClosure F/F)),
        U.IsMaximal → U.LiesOver v.asIdeal →
        (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ U) →
        HasCharpolyOn (ρ g⁻¹).val (fixedVectors ρ (U.inertia Gal(AlgebraicClosure F/F))) Q) →
      ∀ z : ℂ, 3/2 < z.re →
        (w v z)⁻¹ = ((Q.map ι).roots.map fun a =>
          (1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹).prod

theorem weight_one_of_true_factors (hw : HasseWeilWithTrueFactors)
    {W : WeierstrassCurve F} {w : Place → ℂ → ℂ} (he : EulerDescription W w)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hr : RealizesAway ℓ w) :
    WeightOneData ℓ W.LSeries := by
  classical
  obtain ⟨ι, ρ, S, P, hρ, hP, hi, hp, localEq⟩ := hr
  obtain ⟨Q, β, μ, N, m, ε, ξ, hQ, hb, _, hN, _, hξ, hprod, _, hz, hodd, _⟩ :=
    hw F ℚ ℓ (algebraMap ℚ (PadicAlgCl ℓ)) ι 1 2 ρ S P hρ hP hi
      (by simpa only [Nat.cast_one, ← Real.sqrt_eq_rpow] using hp)
  have hm := hodd (⟨0, rfl⟩ : Odd 1)
  subst m
  have ht : {v : Place | (ℓ : 𝓞 F) ∈ v.asIdeal}.Finite := by
    simpa using Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)}) (by
      simpa using (Nat.cast_ne_zero.mpr hℓ.out.ne_zero : (ℓ : 𝓞 F) ≠ 0))
  let T := ht.toFinset
  have hT (v : Place) : v ∈ T ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := by simp [T]
  have hn (v : Place) : ∃ n : ℕ, 0 < n ∧ (v ∈ T → Ideal.absNorm v.asIdeal = ℓ ^ n) := by
    by_cases hv : v ∈ T
    · obtain ⟨n, hpos, eq⟩ := norm_above_prime hℓ.out v ((hT v).mp hv)
      exact ⟨n, hpos, fun _ => eq⟩
    · exact ⟨1, Nat.one_pos, fun h => (hv h).elim⟩
  choose d hd eq using hn
  choose a b ha hb' roots using he.1
  let idx := T ×ˢ (Finset.univ : Finset Bool)
  let α (i : Place × Bool) := if i.2 then b i.1 else a i.1
  refine ⟨Place, Place × Bool, w, T, idx, fun i => d i.1, α, N, μ, β, ξ,
    fun i _ => hd i.1, ?_, ?_, he.2, Nat.cast_pos.mpr hN, hb.2, hξ, hz, ?_⟩
  · intro i h
    have hv := (Finset.mem_product.mp h).1
    rw [← root_bound (n := d i.1) hℓ.out, ← eq i.1 hv]
    unfold α
    split
    · exact hb' _
    · exact ha _
  · intro z _
    unfold idx
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [roots v z, eq v hv, power_coordinate hℓ.out]
    rw [Fintype.prod_bool]
    simp [α, mul_comm]
  · intro s hs
    obtain ⟨y, hy, e⟩ := hprod s hs
    refine ⟨y, ?_, ?_⟩
    · let A := fun v : Place => v ∉ T
      let B := fun v : Place => (ℓ : 𝓞 F) ∉ v.asIdeal
      have eAB : ∀ v, A v ↔ B v := fun v => not_congr (hT v)
      let φ : {v // A v} ≃ {v // B v} := Equiv.subtypeEquivRight eAB
      have transported := (Equiv.hasProd_iff φ).mpr hy
      refine transported.congr_fun fun v => ?_
      have e₁ : -(((1 : ℕ) : ℂ) / 2) - s = -(s + 1/2) := by push_cast; ring
      have hs' : 3/2 < (s + 1/2).re := by
        simp only [add_re, div_ofNat_re, one_re]
        linarith
      have hv := localEq v.1 ((eAB v.1).mp v.2) (Q v.1) (hQ v.1) (s + 1/2) hs'
      change (w v.1 (s + 1/2))⁻¹ = (((Q v.1).map ι).roots.map fun a =>
        (1 - a * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(((1 : ℕ) : ℂ)/2) - s))⁻¹).prod
      rw [e₁]
      exact hv
    · simpa only [pow_zero, one_mul, Complex.ofReal_natCast] using e

theorem analytic_of_true_factors (hw : HasseWeilWithTrueFactors)
    (W : WeierstrassCurve F) [W.IsElliptic] {w : Place → ℂ → ℂ}
    (he : EulerDescription W w)
    (h₂ : RealizesAway 2 w) (h₃ : RealizesAway 3 w) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = W.LSeries z :=
  entire_of_pair (weight_one_of_true_factors hw he h₂) (weight_one_of_true_factors hw he h₃)

end TwoPrime

#print axioms TwoPrime.weight_one_of_true_factors
#print axioms TwoPrime.analytic_of_true_factors
