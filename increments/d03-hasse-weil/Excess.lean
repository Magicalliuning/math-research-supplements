import Periods
import Lines

/-!
# Entire continuation with only local divisibility

Surplus reciprocal roots need not have bounded norm. Away from the auxiliary
prime each one forbids at most one translate in any given period progression.
-/

namespace TwoPrime
open NumberField IsDedekindDomain Complex Polynomial Filter FontaineMazurTheory

theorem sparse_local {p q : ℕ} (hp : p.Prime) (hq : 1 < q) (ha : ¬p ∣ q)
    (M : Multiset ℂ) :
    SparseZeros p (fun z => (M.map fun a => 1 - a * (q : ℂ) ^ (-z)).prod) := by
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  refine ⟨root_product_diff _ hq0.ne' M, fun z => ?_⟩
  let P : ℂ[X] := (M.map fun a => 1 - C a * X).prod
  have evalP (x : ℂ) : P.eval x = (M.map fun a => 1 - a * x).prod := by
    simp [P, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
  have hn : P ≠ 0 := by
    intro h
    have := evalP 0
    simp [h] at this
  filter_upwards [avoid_local hp hq ha hn z] with n h
  have key (s : ℂ) : (q : ℂ) ^ (-s) = phase q s := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hq0.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), mul_comm]
    rfl
  rw [evalP] at h
  simpa only [key] using h

/-- Correct a right half-plane function by an entire product with sparse
zeros before applying the weight-one completion. -/
def WithExcess (p : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ E : ℂ → ℂ, SparseZeros p E ∧ (∀ z : ℂ, 3/2 < z.re → E z ≠ 0) ∧
    WeightOneData p (fun z => f z * (E z)⁻¹)

theorem corrected_with_excess {p : ℕ} (hp : p.Prime) {f : ℂ → ℂ}
    (h : WithExcess p f) :
    ∃ (D B : ℂ[X]) (A : ℂ → ℂ), D.eval 0 = 1 ∧ Differentiable ℂ A ∧
      (∀ z : ℂ, 1/2 < z.re → D.eval (phase p z) ≠ 0) ∧
      (∀ z : ℂ, z.re ≤ 1/2 → ∀ᶠ n in cofinite, A (z + offset p n) ≠ 0) ∧
      ∀ z : ℂ, 3/2 < z.re → D.eval (phase p z) * f z = B.eval (phase p z) * A z := by
  obtain ⟨E, ⟨de, he⟩, ne, hw⟩ := h
  obtain ⟨D, B, A, h0, da, nd, na, e⟩ := hw.corrected (by exact_mod_cast hp.one_lt)
  refine ⟨D, B, fun z => A z * E z, h0, da.mul de, nd, ?_, ?_⟩
  · intro z hz
    filter_upwards [he z, avoid_axis hp z] with n hn hi
    exact mul_ne_zero (na _ (by simpa using hz) hi) hn
  · intro z hz
    change D.eval (phase p z) * f z = B.eval (phase p z) * (A z * E z)
    have key : D.eval (phase p z) * (f z * (E z)⁻¹) = B.eval (phase p z) * A z := e z hz
    rw [← mul_assoc, ← key, mul_assoc, mul_assoc, inv_mul_cancel₀ (ne z hz), mul_one]

theorem entire_of_excess {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {f : ℂ → ℂ} (h₁ : WithExcess p f) (h₂ : WithExcess q f) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 3/2 < z.re → L z = f z := by
  obtain ⟨D, B, A, _, da, nd, na, e⟩ := corrected_with_excess hp h₁
  obtain ⟨Q, R, H, h0, dh, _, _, e'⟩ := corrected_with_excess hq h₂
  have dr : Differentiable ℂ (fun z => R.eval (phase q z)) :=
    R.differentiable.comp ((differentiable_id.neg.mul_const (Real.log q : ℂ)).cexp)
  have hQ : Q ≠ 0 := by intro h; simp [h] at h0
  exact glue_with_excess hp hq hne (G := fun z => R.eval (phase q z) * H z)
    da (dr.mul dh) hQ nd na e e'

variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem away_norm {p : ℕ} (hp : p.Prime) (v : Pl) (h : (p : 𝓞 F) ∉ v.asIdeal) :
    ¬p ∣ Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨q, n, _, hm, hq, e⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [e]
  intro hd
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact h (by rw [hpq]; exact hm)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {w : HeightOneSpectrum (𝓞 F) → ℂ → ℂ}

theorem GoodData.with_excess {W : WeierstrassCurve F} (d : GoodData F ℓ w)
    (h : d.Excess) (hw : HasseWeilWithTrueFactors) (he : EulerDescription W w) :
    WithExcess ℓ W.LSeries := by
  classical
  obtain ⟨Q, β, μ, N, m, ε, ξ, hQ, hb, _, hN, _, hξ, hprod, _, hz, hodd, _⟩ :=
    hw F ℚ ℓ (algebraMap ℚ (PadicAlgCl ℓ)) d.ι 1 2 d.ρ d.S d.P d.cont d.unram d.integral
      (by simpa only [Nat.cast_one, ← Real.sqrt_eq_rpow] using d.pure)
  have hm := hodd (⟨0, rfl⟩ : Odd 1)
  subst m
  have existsM (v : Pl) : ∃ M : Multiset ℂ,
      (v ∉ d.S ∨ (ℓ : 𝓞 F) ∈ v.asIdeal → M = 0) ∧
      ((ℓ : 𝓞 F) ∉ v.asIdeal → ∀ z : ℂ,
        (((Q v).map d.ι).roots.map fun b => 1 - b * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)).prod =
        w v z * (M.map fun b => 1 - b * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)).prod) := by
    by_cases hv : (ℓ : 𝓞 F) ∈ v.asIdeal
    · exact ⟨0, fun _ => rfl, fun hn => (hn hv).elim⟩
    by_cases hs : v ∈ d.S
    · obtain ⟨M, e⟩ := h v hs hv (Q v) (hQ v)
      exact ⟨M, fun h' => (h'.elim (fun n => n hs) hv).elim, fun _ => e⟩
    refine ⟨0, fun _ => rfl, fun _ z => ?_⟩
    have e := d.factor_at_good v hs (Q v) (hQ v) z
    rw [Multiset.prod_map_inv] at e
    simpa using (inv_injective e).symm
  choose M hM eM using existsM
  let r (v : Pl) (z : ℂ) := ((M v).map fun b => 1 - b * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)).prod
  let E (z : ℂ) := ∏ v ∈ d.S, r v z
  have trivialR (v : Pl) (h' : v ∉ d.S ∨ (ℓ : 𝓞 F) ∈ v.asIdeal) (z : ℂ) : r v z = 1 := by
    simp [r, hM v h']
  have sp (v : Pl) : SparseZeros ℓ (r v) := by
    by_cases hv : (ℓ : 𝓞 F) ∈ v.asIdeal
    · rw [show r v = fun _ => 1 from funext (trivialR v (.inr hv))]
      exact ⟨differentiable_const _, fun _ => .of_forall fun _ => one_ne_zero⟩
    exact sparse_local hℓ.out (NumberField.HeightOneSpectrum.one_lt_absNorm v)
      (away_norm hℓ.out v hv) (M v)
  have sparse : SparseZeros ℓ E := by
    refine ⟨.fun_finsetProd (fun v _ => (sp v).1), fun z => ?_⟩
    filter_upwards [(eventually_all_finset d.S).mpr fun v _ => (sp v).2 z] with n hn
    exact Finset.prod_ne_zero_iff.mpr hn
  have ht : {v : Pl | (ℓ : 𝓞 F) ∈ v.asIdeal}.Finite := by
    simpa using Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)}) (by
      simpa using (Nat.cast_ne_zero.mpr hℓ.out.ne_zero : (ℓ : 𝓞 F) ≠ 0))
  let T := ht.toFinset
  have hT (v : Pl) : v ∈ T ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := by simp [T]
  let W' (v : Pl) (z : ℂ) := w v z * r v z
  have completion (s : ℂ) (hs : 1 < s.re) : ∃ y : ℂ,
      HasProd (fun v : {v // v ∉ T} => (W' v.val (s + 1/2))⁻¹) y ∧
      ξ s = ((N : ℝ) : ℂ) ^ (s/2) * (μ.map fun k : ℕ => Gammaℝ (s + (k : ℂ)/2)).prod *
        (β.map fun a => (1 - a * ((ℓ : ℝ) : ℂ) ^ (-s))⁻¹).prod * y := by
    obtain ⟨y, hy, e⟩ := hprod s hs
    refine ⟨y, ?_, by simpa only [pow_zero, one_mul, Complex.ofReal_natCast] using e⟩
    let A := fun v : Pl => v ∉ T
    let B := fun v : Pl => (ℓ : 𝓞 F) ∉ v.asIdeal
    have eAB : ∀ v, A v ↔ B v := fun v => not_congr (hT v)
    let φ : {v // A v} ≃ {v // B v} := Equiv.subtypeEquivRight eAB
    refine ((Equiv.hasProd_iff φ).mpr hy).congr_fun fun v => ?_
    change (W' v.1 (s + 1/2))⁻¹ = (((Q v.1).map d.ι).roots.map fun a =>
      (1 - a * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-(((1 : ℕ) : ℂ)/2) - s))⁻¹).prod
    rw [show -(((1 : ℕ) : ℂ)/2) - s = -(s + 1/2) by push_cast; ring,
      Multiset.prod_map_inv, eM v.1 ((eAB v.1).mp v.2)]
  have nonzero (z : ℂ) (hzr : 3/2 < z.re) : E z ≠ 0 := by
    let s := z - 1/2
    have hs : 1 < s.re := by
      simp only [s, sub_re, div_ofNat_re, one_re]
      linarith
    obtain ⟨y, hy, e⟩ := completion s hs
    rw [show s + 1/2 = z from sub_add_cancel _ _] at hy
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    by_cases hv : v ∈ T
    · rw [trivialR v (.inr ((hT v).mp hv))]
      exact one_ne_zero
    intro h0
    have hy0 : y = 0 := hy.unique (hasProd_zero_of_exists_eq_zero
      ⟨⟨v, hv⟩, by simp [W', h0]⟩)
    rw [hy0, mul_zero] at e
    linarith [hz s e]
  refine ⟨E, sparse, nonzero, ?_⟩
  have hn (v : Pl) : ∃ n : ℕ, 0 < n ∧ (v ∈ T → Ideal.absNorm v.asIdeal = ℓ ^ n) := by
    by_cases hv : v ∈ T
    · obtain ⟨n, hpos, eq⟩ := norm_above_prime hℓ.out v ((hT v).mp hv)
      exact ⟨n, hpos, fun _ => eq⟩
    · exact ⟨1, Nat.one_pos, fun h' => (hv h').elim⟩
  choose k hk eq using hn
  choose a b ha hb' roots using he.1
  let idx := T ×ˢ (Finset.univ : Finset Bool)
  let α (i : Pl × Bool) := if i.2 then b i.1 else a i.1
  refine ⟨Pl, Pl × Bool, W', T, idx, fun i => k i.1, α, N, μ, β, ξ,
    fun i _ => hk i.1, ?_, ?_, ?_, Nat.cast_pos.mpr hN, hb.2, hξ, hz, completion⟩
  · intro i hi
    have hv := (Finset.mem_product.mp hi).1
    rw [← root_bound (n := k i.1) hℓ.out, ← eq i.1 hv]
    unfold α
    split
    · exact hb' _
    · exact ha _
  · intro z _
    unfold idx
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun v hv => ?_
    unfold W'
    rw [trivialR v (.inr ((hT v).mp hv)), mul_one, roots v z, eq v hv,
      power_coordinate hℓ.out, Fintype.prod_bool]
    simp [α, mul_comm]
  · intro z hz'
    have hprodE : HasProd (fun v => (r v z)⁻¹) (E z)⁻¹ := by
      unfold E
      rw [← Finset.prod_inv_distrib]
      exact hasProd_prod_of_ne_finset_one fun v hv => by rw [trivialR v (.inl hv), inv_one]
    exact ((he.2 z hz').mul hprodE).congr_fun fun v => mul_inv _ _

end TwoPrime

#print axioms TwoPrime.sparse_local
#print axioms TwoPrime.corrected_with_excess
#print axioms TwoPrime.entire_of_excess
#print axioms TwoPrime.GoodData.with_excess
