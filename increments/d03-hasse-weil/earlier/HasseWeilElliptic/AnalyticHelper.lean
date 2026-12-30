module

public import Mathlib

/-!
# Analytic & algebraic helper lemmas for Hasse--Weil analytic continuation

Pure Mathlib lemmas (zero custom dependencies):
1. `prod_one_sub_eq_of_count_eq`: equality of local Euler factors at `p` from
   `SameFactors.count_roots` and Ramanujan-type root norm bounds `‖α‖ ≤ 1`.
2. `powerSum_eq_of_prod_one_sub_eq`: equality of positive power sums from equality of
   local Euler factors `∏ (1 - α p^{-s})`.
3. `exists_analytic_of_completed`: deriving global entire analytic continuation of `f`
   from an entire completed function `ξ` with `m = 0` and Gammaℝ factors.
-/

@[expose] public section

namespace HasseWeilBridge

open Complex Polynomial
open scoped ComplexConjugate

private lemma prod_one_sub_filter_ne_zero (M : Multiset ℂ) (x : ℂ) :
    (M.map fun α => 1 - α * x).prod =
      ((M.filter (· ≠ 0)).map fun α => 1 - α * x).prod := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    by_cases ha : a = 0
    · subst ha
      simp [ih]
    · simp [ha, ih]

private lemma sum_pow_filter_ne_zero (M : Multiset ℂ) {j : ℕ} (hj : 0 < j) :
    (M.map (· ^ j)).sum = ((M.filter (· ≠ 0)).map (· ^ j)).sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    by_cases ha : a = 0
    · subst ha
      simp [hj.ne', ih]
    · simp [ha, ih]

/-- If two multisets `A, B` of complex numbers with `‖α‖ ≤ 1` satisfy the functional-equation
root-count identity `A.count β + B.count (p / conj β) = B.count β + A.count (p / conj β)` for all
`β`, then they have the same nonzero multiplicities and hence identical Euler factors at `p`. -/
theorem prod_one_sub_eq_of_count_eq {A B : Multiset ℂ} {p : Nat.Primes}
    (hA : ∀ α ∈ A, ‖α‖ ≤ 1) (hB : ∀ β ∈ B, ‖β‖ ≤ 1)
    (hcount : ∀ β : ℂ,
      A.count β + B.count ((p : ℕ) / conj β) = B.count β + A.count ((p : ℕ) / conj β))
    (s : ℂ) :
    (A.map fun α => 1 - α * ((p : ℕ) : ℂ) ^ (-s)).prod =
      (B.map fun β => 1 - β * ((p : ℕ) : ℂ) ^ (-s)).prod := by
  have hfilt : A.filter (· ≠ 0) = B.filter (· ≠ 0) := by
    ext β
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with hβ
    · by_cases hnorm : ‖β‖ ≤ 1
      · have hgt : 1 < ‖((p : ℕ) : ℂ) / conj β‖ := by
          rw [norm_div, Complex.norm_conj, Complex.norm_natCast]
          have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
          have hβpos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
          rw [one_lt_div hβpos]
          linarith
        have hA0 : A.count (((p : ℕ) : ℂ) / conj β) = 0 :=
          Multiset.count_eq_zero.mpr fun hm => not_lt_of_ge (hA _ hm) hgt
        have hB0 : B.count (((p : ℕ) : ℂ) / conj β) = 0 :=
          Multiset.count_eq_zero.mpr fun hm => not_lt_of_ge (hB _ hm) hgt
        have hc := hcount β
        rw [hA0, hB0, add_zero, add_zero] at hc
        exact hc
      · have hA0 : A.count β = 0 :=
          Multiset.count_eq_zero.mpr fun hm => hnorm (hA _ hm)
        have hB0 : B.count β = 0 :=
          Multiset.count_eq_zero.mpr fun hm => hnorm (hB _ hm)
        rw [hA0, hB0]
    · rfl
  rw [prod_one_sub_filter_ne_zero A, prod_one_sub_filter_ne_zero B, hfilt]

private lemma prod_one_sub_poly_eval_zero (M : Multiset ℂ) :
    (M.map fun α => 1 - Polynomial.C α * Polynomial.X).prod.eval 0 = 1 := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih => simp [ih]

private lemma prod_one_sub_poly_ne_zero (M : Multiset ℂ) :
    (M.map fun α => 1 - Polynomial.C α * Polynomial.X).prod ≠ 0 := fun h => by
  have := prod_one_sub_poly_eval_zero M
  rw [h, Polynomial.eval_zero] at this
  exact zero_ne_one this

private lemma roots_one_sub_C_mul_X {a : ℂ} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).roots = {a⁻¹} := by
  have hfac : (1 : ℂ[X]) - Polynomial.C a * Polynomial.X =
      Polynomial.C (-a) * (Polynomial.X - Polynomial.C a⁻¹) := by
    rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ ha, map_neg, map_neg, map_one]
    ring
  rw [hfac, Polynomial.roots_C_mul _ (neg_ne_zero.mpr ha), Polynomial.roots_X_sub_C]

private lemma roots_prod_one_sub_poly (M : Multiset ℂ) :
    (M.map fun α => 1 - Polynomial.C α * Polynomial.X).prod.roots =
      (M.filter (· ≠ 0)).map (·⁻¹) := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    by_cases ha : a = 0
    · subst ha
      simp [ih]
    · have h1 : (1 : ℂ[X]) - Polynomial.C a * Polynomial.X ≠ 0 := fun h => by
        have := congrArg (Polynomial.eval 0) h
        simp at this
      have h2 := prod_one_sub_poly_ne_zero M
      have hfilt_cons : (a ::ₘ M).filter (· ≠ 0) = a ::ₘ M.filter (· ≠ 0) :=
        Multiset.filter_cons_of_pos M ha
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul (mul_ne_zero h1 h2),
        roots_one_sub_C_mul_X ha, ih, hfilt_cons, Multiset.map_cons]
      rfl

/-- If two multisets `A, B` give the same Euler factor `∏ (1 - α p^{-s})` for all `s : ℂ`,
then their positive power sums agree. -/
theorem powerSum_eq_of_prod_one_sub_eq {A B : Multiset ℂ} {p : Nat.Primes}
    (heq : ∀ s : ℂ,
      (A.map fun α => 1 - α * ((p : ℕ) : ℂ) ^ (-s)).prod =
        (B.map fun β => 1 - β * ((p : ℕ) : ℂ) ^ (-s)).prod)
    {j : ℕ} (hj : 0 < j) :
    (A.map (· ^ j)).sum = (B.map (· ^ j)).sum := by
  let f : ℂ[X] := (A.map fun α => 1 - Polynomial.C α * Polynomial.X).prod
  let g : ℂ[X] := (B.map fun β => 1 - Polynomial.C β * Polynomial.X).prod
  have heval_poly (M : Multiset ℂ) (z : ℂ) :
      (M.map fun α => 1 - Polynomial.C α * Polynomial.X).prod.eval z =
        (M.map fun α => 1 - α * z).prod := by
    induction M using Multiset.induction with
    | empty => simp
    | cons a M ih => simp [Polynomial.eval_mul, ih]
  have hlog : Complex.log ((p : ℕ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hfg_eval : ∀ z : ℂ, z ≠ 0 → f.eval z = g.eval z := by
    intro z hz
    let s : ℂ := -(Complex.log z / Complex.log ((p : ℕ) : ℂ))
    have hpow : ((p : ℕ) : ℂ) ^ (-s) = z := by
      rw [neg_neg, Complex.cpow_def_of_ne_zero hp0, mul_div_cancel₀ _ hlog, Complex.exp_log hz]
    have h := heq s
    rw [hpow] at h
    rw [heval_poly, heval_poly, h]
  have hfg : f = g := by
    by_contra hne
    have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨z, hz⟩ := Set.Infinite.exists_notMem_finset
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))) (f - g).roots.toFinset
    have hz0 : z ≠ 0 := by
      intro h0
      exact hz.1.2 (by simp [h0])
    have hroot : (f - g).eval z = 0 := by
      rw [Polynomial.eval_sub, hfg_eval z hz0, sub_self]
    exact hz.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr hroot))
  have hroots : (A.filter (· ≠ 0)).map (·⁻¹) = (B.filter (· ≠ 0)).map (·⁻¹) := by
    rw [← roots_prod_one_sub_poly A, ← roots_prod_one_sub_poly B]
    exact congrArg Polynomial.roots hfg
  have hfilt : A.filter (· ≠ 0) = B.filter (· ≠ 0) :=
    Multiset.map_injective inv_injective hroots
  rw [sum_pow_filter_ne_zero A hj, sum_pow_filter_ne_zero B hj, hfilt]

private lemma differentiable_inv_gammaR_prod (μ : Multiset ℂ) :
    Differentiable ℂ (fun s : ℂ => (μ.map fun a => (Complex.Gammaℝ (s + a))⁻¹).prod) := by
  induction μ using Multiset.induction with
  | empty =>
    simp [differentiable_const]
  | cons a μ ih =>
    have hstep : (fun s : ℂ => ((a ::ₘ μ).map fun b => (Complex.Gammaℝ (s + b))⁻¹).prod) =
        fun s : ℂ => (Complex.Gammaℝ (s + a))⁻¹ * (μ.map fun b => (Complex.Gammaℝ (s + b))⁻¹).prod := by
      funext s
      simp
    rw [hstep]
    exact (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)).mul ih

/-- From an entire completed function `ξ` with `m = 0` and Gammaℝ factors whose shifts have
nonnegative real part, dividing out the conductor power and Gamma factors yields an entire
continuation `L` agreeing with `f` on `Re(s) > 3/2`. -/
theorem exists_analytic_of_completed {N : ℝ} (hN : 0 < N) {μ : Multiset ℂ}
    (hμ : ∀ a ∈ μ, 0 ≤ a.re) {ξ f : ℂ → ℂ} (hξ : Differentiable ℂ ξ)
    (heq : ∀ s : ℂ, 1 < s.re →
      ξ s = (N : ℂ) ^ (s / 2) * (μ.map fun a => Complex.Gammaℝ (s + a)).prod * f (s + 1 / 2)) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = f s := by
  let L : ℂ → ℂ := fun z =>
    ξ (z - 1 / 2) * (N : ℂ) ^ (-((z - 1 / 2) / 2)) *
      (μ.map fun a => (Complex.Gammaℝ (z - 1 / 2 + a))⁻¹).prod
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hdiff : Differentiable ℂ L := by
    refine ((hξ.comp (differentiable_id.sub_const _)).mul ?_).mul
      ((differentiable_inv_gammaR_prod μ).comp (differentiable_id.sub_const _))
    exact (((differentiable_id.sub_const _).div_const 2).neg).const_cpow (Or.inl hN0)
  refine ⟨L, fun z => hdiff.analyticAt z, fun z hz => ?_⟩
  let s : ℂ := z - 1 / 2
  have hs : 1 < s.re := by
    simp only [s, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
    linarith
  have hsz : s + 1 / 2 = z := sub_add_cancel z (1 / 2)
  have h1 : (N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-(s / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ hN0, add_neg_cancel, Complex.cpow_zero]
  have hΓne : (μ.map fun a => Complex.Gammaℝ (s + a)).prod ≠ 0 := by
    refine Multiset.prod_ne_zero ?_
    intro hmem
    obtain ⟨a, ha, hzero⟩ := Multiset.mem_map.mp hmem
    have hre : 0 < (s + a).re := by
      rw [Complex.add_re]
      linarith [hμ a ha]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hre hzero
  have h2 : (μ.map fun a => Complex.Gammaℝ (s + a)).prod *
      (μ.map fun a => (Complex.Gammaℝ (s + a))⁻¹).prod = 1 := by
    rw [Multiset.prod_map_inv, mul_inv_cancel₀ hΓne]
  show ξ s * (N : ℂ) ^ (-(s / 2)) * (μ.map fun a => (Complex.Gammaℝ (s + a))⁻¹).prod = f z
  rw [heq s hs, hsz]
  calc
    (N : ℂ) ^ (s / 2) * (μ.map fun a => Complex.Gammaℝ (s + a)).prod * f z *
        (N : ℂ) ^ (-(s / 2)) * (μ.map fun a => (Complex.Gammaℝ (s + a))⁻¹).prod
      = ((N : ℂ) ^ (s / 2) * (N : ℂ) ^ (-(s / 2))) *
          ((μ.map fun a => Complex.Gammaℝ (s + a)).prod *
            (μ.map fun a => (Complex.Gammaℝ (s + a))⁻¹).prod) * f z := by ring
    _ = f z := by rw [h1, h2, one_mul, one_mul]

end HasseWeilBridge
