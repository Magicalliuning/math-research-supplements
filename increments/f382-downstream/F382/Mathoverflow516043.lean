module

public import F382.Hilbert7
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Disproof of Mathoverflow 516043 from Schanuel's Conjecture

Matches `FormalConjectures/Mathoverflow/516043.lean` (`Mathoverflow516043.mathoverflow_516043`)
verbatim: proves there do not exist disjoint nonempty finite sets `A, B ⊆ ℕ \ {0}` with
`∑ n ∈ A, 1 / n ^ √2 = ∑ n ∈ B, 1 / n ^ √2`.
-/

@[expose] public section

namespace F382.Mathoverflow516043

open IntermediateField MvPolynomial

private lemma padicValRat_finset_prod {ι : Type*} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [padicValRat.mul ha0 hprod0, ih hs0]

private lemma finset_prod_rpow_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow ha0 (Finset.prod_nonneg hs0), ih hs0]

private lemma prod_prime_zpow_eq_one_iff {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (a : Fin k → ℤ)
    (hprod : (∏ i : Fin k, (p i : ℚ) ^ (a i)) = 1) :
    ∀ i, a i = 0 := by
  intro i
  have : Fact (p i).Prime := ⟨hp i⟩
  have hne : ∀ j : Fin k, (p j : ℚ) ^ (a j) ≠ 0 := fun j =>
    zpow_ne_zero (a j) (Nat.cast_ne_zero.mpr (hp j).ne_zero)
  have hv := congrArg (padicValRat (p i)) hprod
  rw [padicValRat_finset_prod (p i) Finset.univ (fun j => (p j : ℚ) ^ (a j)) (fun j _ => hne j),
    padicValRat.one] at hv
  have hterm : ∀ j : Fin k, padicValRat (p i) ((p j : ℚ) ^ (a j)) = if j = i then a i else 0 := by
    intro j
    rw [padicValRat.zpow (p j : ℚ)]
    split_ifs with hji
    · subst hji
      rw [padicValRat.self (hp j).one_lt, mul_one]
    · have hndvd : ¬ p i ∣ p j := by
        intro hd
        have heq := (Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd
        exact hji (hinj heq.symm)
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hndvd, Nat.cast_zero, mul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hv
  exact hv

private lemma linearIndependent_logs_and_sqrt2_logs
    (hSchanuel : F382.Upstream.SchanuelStatement) {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (Fin.append (fun i : Fin k => (Real.log (p i) : ℂ))
      (fun i : Fin k => (-(Real.sqrt 2) * Real.log (p i) : ℂ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let g₁ : Fin k → ℚ := fun i => g (Fin.castAdd k i)
  let g₂ : Fin k → ℚ := fun i => g (Fin.natAdd k i)
  have hreal : (∑ i : Fin k, (g₁ i : ℝ) * Real.log (p i)) -
      Real.sqrt 2 * (∑ i : Fin k, (g₂ i : ℝ) * Real.log (p i)) = 0 := by
    have hsplit : (∑ i : Fin k, (g₁ i : ℂ) * (Real.log (p i) : ℂ)) +
        (∑ i : Fin k, (g₂ i : ℂ) * (-(Real.sqrt 2 : ℂ) * (Real.log (p i) : ℂ))) = 0 := by
      rw [Fin.sum_univ_add] at hg
      simp only [Algebra.smul_def, eq_ratCast, Fin.append_left, Fin.append_right] at hg
      exact hg
    have hre := congrArg Complex.re hsplit
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.zero_re] at hre
    have h1 : ∀ i : Fin k, ((g₁ i : ℂ) * (Real.log (p i) : ℂ)).re = (g₁ i : ℝ) * Real.log (p i) := by
      intro i
      rw [show (g₁ i : ℂ) = ((g₁ i : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : ∀ i : Fin k, ((g₂ i : ℂ) * (-(Real.sqrt 2 : ℂ) * (Real.log (p i) : ℂ))).re =
        -(Real.sqrt 2 * ((g₂ i : ℝ) * Real.log (p i))) := by
      intro i
      have : (g₂ i : ℂ) * (-(Real.sqrt 2 : ℂ) * (Real.log (p i) : ℂ)) =
          ((-(Real.sqrt 2 * ((g₂ i : ℝ) * Real.log (p i))) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    simp_rw [h1, h2] at hre
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hre
    linarith
  let D : ℕ := ∏ j : Fin (k + k), (g j).den
  have hDpos : 0 < D := Finset.prod_pos fun j _ => (g j).pos
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  let a : Fin k → ℤ := fun i => (g₁ i).num * ((D / (g₁ i).den : ℕ) : ℤ)
  let b : Fin k → ℤ := fun i => (g₂ i).num * ((D / (g₂ i).den : ℕ) : ℤ)
  have ha_eq : ∀ i, (a i : ℝ) = (D : ℝ) * (g₁ i : ℝ) := by
    intro i
    have hdvd : (g₁ i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ (Fin.castAdd k i))
    have hden : ((g₁ i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g₁ i).den_nz
    have hdiv : (((D / (g₁ i).den : ℕ) : ℤ) : ℝ) = (D : ℝ) / ((g₁ i).den : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_div hdvd hden]
    simp only [a, Int.cast_mul, hdiv, Rat.cast_def]
    field_simp [hden]
  have hb_eq : ∀ i, (b i : ℝ) = (D : ℝ) * (g₂ i : ℝ) := by
    intro i
    have hdvd : (g₂ i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ (Fin.natAdd k i))
    have hden : ((g₂ i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g₂ i).den_nz
    have hdiv : (((D / (g₂ i).den : ℕ) : ℤ) : ℝ) = (D : ℝ) / ((g₂ i).den : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_div hdvd hden]
    simp only [b, Int.cast_mul, hdiv, Rat.cast_def]
    field_simp [hden]
  have hint_log : (∑ i : Fin k, (a i : ℝ) * Real.log (p i)) =
      Real.sqrt 2 * (∑ i : Fin k, (b i : ℝ) * Real.log (p i)) := by
    have h1 : (∑ i : Fin k, (a i : ℝ) * Real.log (p i)) =
        (D : ℝ) * (∑ i : Fin k, (g₁ i : ℝ) * Real.log (p i)) := by
      rw [Finset.mul_sum]; congr 1; ext i; rw [ha_eq i]; ring
    have h2 : (∑ i : Fin k, (b i : ℝ) * Real.log (p i)) =
        (D : ℝ) * (∑ i : Fin k, (g₂ i : ℝ) * Real.log (p i)) := by
      rw [Finset.mul_sum]; congr 1; ext i; rw [hb_eq i]; ring
    rw [h1, h2]
    linear_combination (D : ℝ) * hreal
  let Xq : ℚ := ∏ i : Fin k, (p i : ℚ) ^ (a i)
  let Yq : ℚ := ∏ i : Fin k, (p i : ℚ) ^ (b i)
  have hYpos : (0 : ℝ) < (Yq : ℝ) := by
    simp only [Yq, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast]
    exact Finset.prod_pos fun i _ => zpow_pos (Nat.cast_pos.mpr (hp i).pos) _
  have hpow_eq : (Xq : ℝ) = (Yq : ℝ) ^ Real.sqrt 2 := by
    have hXexp : Real.exp (∑ i : Fin k, (a i : ℝ) * Real.log (p i)) = (Xq : ℝ) := by
      rw [Real.exp_sum]
      simp only [Xq, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast]
      congr 1; ext i
      rw [mul_comm, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (hp i).pos), Real.rpow_intCast]
    have hYexp : Real.exp (∑ i : Fin k, (b i : ℝ) * Real.log (p i)) = (Yq : ℝ) := by
      rw [Real.exp_sum]
      simp only [Yq, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast]
      congr 1; ext i
      rw [mul_comm, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (hp i).pos), Real.rpow_intCast]
    have he := congrArg Real.exp hint_log
    rw [hXexp] at he
    rw [he, Real.rpow_def_of_pos hYpos, ← hYexp, Real.log_exp, mul_comm]
  have hYq1 : Yq = 1 := by
    by_contra hne1
    have hne1R : (Yq : ℝ) ≠ 1 := by exact_mod_cast hne1
    have hsqrt_alg : IsAlgebraic ℚ (Real.sqrt 2) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
      · intro h0
        have := congrArg (fun q : Polynomial ℚ => q.coeff 2) h0
        simp at this
      · simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have htr := F382.Hilbert7.hilbert_7th_problem_real_of_schanuel hSchanuel
      (Yq : ℝ) (Real.sqrt 2) (isAlgebraic_algebraMap Yq) hYpos hne1R hsqrt_alg irrational_sqrt_two
    rw [← hpow_eq] at htr
    exact htr (isAlgebraic_algebraMap Xq)
  have hb0 : ∀ i, b i = 0 := prod_prime_zpow_eq_one_iff p hp hinj b hYq1
  have hXq1 : Xq = 1 := by
    have : (Xq : ℝ) = 1 := by rw [hpow_eq, hYq1, Rat.cast_one, Real.one_rpow]
    exact_mod_cast this
  have ha0 : ∀ i, a i = 0 := prod_prime_zpow_eq_one_iff p hp hinj a hXq1
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hmul : (D : ℝ) * (g₁ i : ℝ) = 0 := by rw [← ha_eq i, ha0 i, Int.cast_zero]
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hDne)
  · have hmul : (D : ℝ) * (g₂ i : ℝ) = 0 := by rw [← hb_eq i, hb0 i, Int.cast_zero]
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hDne)

/-- Negative resolution of `Mathoverflow516043.mathoverflow_516043` from Schanuel's Conjecture. -/
theorem not_mathoverflow_516043_of_schanuel (hSchanuel : F382.Upstream.SchanuelStatement) :
    ¬ ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (∑ n ∈ A, 1 / (n : ℝ) ^ Real.sqrt 2) = ∑ n ∈ B, 1 / (n : ℝ) ^ Real.sqrt 2 := by
  rintro ⟨A, B, hAne, hBne, hdisj, h0A, h0B, hsum⟩
  let S : Finset ℕ := (A ∪ B).biUnion Nat.primeFactors
  let k : ℕ := S.card
  let e : Fin k ≃ S := S.equivFin.symm
  let p : Fin k → ℕ := fun i => (e i).1
  have hp : ∀ i, (p i).Prime := by
    intro i
    have hm : p i ∈ S := (e i).2
    rw [Finset.mem_biUnion] at hm
    obtain ⟨m, _, hpm⟩ := hm
    exact Nat.prime_of_mem_primeFactors hpm
  have hinj : Function.Injective p := fun i j hij => e.injective (Subtype.ext hij)
  let v : Fin k → ℂ := fun i => (Real.log (p i) : ℂ)
  let u : Fin k → ℂ := fun i => (-(Real.sqrt 2) * Real.log (p i) : ℂ)
  let w : Fin k → ℂ := fun i => (((p i : ℝ) ^ (-Real.sqrt 2) : ℝ) : ℂ)
  have hlin : LinearIndependent ℚ (Fin.append v u) :=
    linearIndependent_logs_and_sqrt2_logs hSchanuel p hp hinj
  have hsc := hSchanuel (k + k) (Fin.append v u) hlin
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (Fin.append v w))
  have hexp_v : ∀ i, Complex.exp (v i) = (p i : ℂ) := by
    intro i
    simp only [v, ← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (hp i).pos)]
    exact Complex.ofReal_natCast (p i)
  have hexp_u : ∀ i, Complex.exp (u i) = w i := by
    intro i
    have hu_cast : u i = (((-(Real.sqrt 2) * Real.log (p i)) : ℝ) : ℂ) := by
      simp only [u]; push_cast; rfl
    rw [hu_cast, ← Complex.ofReal_exp]
    dsimp only [w]
    congr 1
    rw [mul_comm, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr (hp i).pos)]
  let T : Set ℂ := Set.range u ∪ Set.range (fun i : Fin k => (p i : ℂ))
  have hsub : Set.range (Fin.append v u) ∪ Set.range (Complex.exp ∘ Fin.append v u) ⊆
      (E : Set ℂ) ∪ T := by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact Or.inl (subset_adjoin ℚ _ ⟨Fin.castAdd k i, by simp⟩)
      · exact Or.inr (Or.inl ⟨i, (Fin.append_right v u i).symm⟩)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · exact Or.inr (Or.inr ⟨i, by simp [hexp_v]⟩)
      · exact Or.inl (subset_adjoin ℚ _ ⟨Fin.natAdd k i, by
          simp only [Function.comp_apply, Fin.append_right]
          exact (hexp_u i).symm⟩)
  have hT_alg : ∀ x ∈ T, IsAlgebraic E x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hsq : IsAlgebraic ℚ (-(Real.sqrt 2 : ℂ)) := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
        · intro h0; have := congrArg (fun q : Polynomial ℚ => q.coeff 2) h0; simp at this
        · simp [show (-(Real.sqrt 2 : ℂ)) ^ 2 = ((Real.sqrt 2 ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hsqE : IsAlgebraic E (-(Real.sqrt 2 : ℂ)) := hsq.tower_top E
      have hvE : IsAlgebraic E (v i) :=
        isAlgebraic_algebraMap (R := E) ⟨v i, subset_adjoin ℚ _ ⟨Fin.castAdd k i, by simp⟩⟩
      exact (hsqE.isIntegral.mul hvE.isIntegral).isAlgebraic
    · exact (isAlgebraic_algebraMap (p i : ℚ)).tower_top E
  have htrdeg_E : ((k + k : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ E := by
    have hmono : Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
          (Set.range (Fin.append v u) ∪ Set.range (Complex.exp ∘ Fin.append v u))) ≤
        Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ((E : Set ℂ) ∪ T)) := by
      have hle := IntermediateField.adjoin.mono ℚ _ _ hsub
      exact trdeg_le_of_injective (IntermediateField.inclusion hle)
        (IntermediateField.inclusion hle).injective
    exact hsc.trans (hmono.trans (F382.Hilbert7.trdeg_le_of_adjoin_algebraic hT_alg))
  have hind_vw : AlgebraicIndependent ℚ (Fin.append v w) :=
    F382.Hilbert7.algebraicIndependent_of_trdeg_ge (Fin.append v w) htrdeg_E
  have hind_w : AlgebraicIndependent ℚ w := by
    have hcomp := hind_vw.comp (Fin.natAdd k) (Fin.natAdd_injective k k)
    have hfun : (Fin.append v w ∘ Fin.natAdd k) = w := by
      ext i
      exact Fin.append_right v w i
    rwa [hfun] at hcomp
  let expVec : ℕ → (Fin k →₀ ℕ) := fun n =>
    Finsupp.equivFunOnFinite.symm (fun i => n.factorization (p i))
  have hexpVec_apply : ∀ n i, expVec n i = n.factorization (p i) := by
    intro n i; rfl
  have hfactor : ∀ n ∈ A ∪ B, (n : ℕ) = ∏ i : Fin k, (p i) ^ (expVec n i) := by
    intro n hn
    have hn0 : n ≠ 0 := by
      rw [Finset.mem_union] at hn
      rcases hn with hA | hB
      · exact fun h => h0A (h ▸ hA)
      · exact fun h => h0B (h ▸ hB)
    have hsubS : n.factorization.support ⊆ S := by
      intro q hq
      rw [Nat.support_factorization] at hq
      exact Finset.mem_biUnion.mpr ⟨n, hn, hq⟩
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    conv_lhs => rw [← hprod]
    rw [Finsupp.prod]
    have h1 : ∏ q ∈ n.factorization.support, q ^ n.factorization q =
        ∏ q ∈ S, q ^ n.factorization q := by
      refine Finset.prod_subset hsubS ?_
      intro q _ hq
      rw [Finsupp.notMem_support_iff.mp hq, pow_zero]
    rw [h1, ← Finset.prod_coe_sort S]
    symm
    refine Fintype.prod_equiv e (fun i => (p i) ^ (expVec n i))
      (fun q : S => (q : ℕ) ^ n.factorization (q : ℕ)) ?_
    intro i
    simp [p, hexpVec_apply]
  have hexpVec_inj : ∀ {m n : ℕ}, m ∈ A ∪ B → n ∈ A ∪ B → expVec m = expVec n → m = n := by
    intro m n hm hn h
    rw [hfactor m hm, hfactor n hn, h]
  have haeval_mon : ∀ n ∈ A ∪ B,
      MvPolynomial.aeval w (MvPolynomial.monomial (expVec n) (1 : ℚ)) =
        (((1 / (n : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)) := by
    intro n hn
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    have hprod_eq : (expVec n).prod (fun i d => (w i) ^ d) = ∏ i : Fin k, (w i) ^ (expVec n i) := by
      rw [Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ _) ?_
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod_eq]
    have hreal : (∏ i : Fin k, ((p i : ℝ) ^ (-Real.sqrt 2)) ^ (expVec n i)) =
        1 / (n : ℝ) ^ Real.sqrt 2 := by
      have hterm : ∀ i : Fin k, ((p i : ℝ) ^ (-Real.sqrt 2)) ^ (expVec n i) =
          ((p i : ℝ) ^ (expVec n i)) ^ (-Real.sqrt 2) := by
        intro i
        have hppos : (0 : ℝ) ≤ (p i : ℝ) := Nat.cast_nonneg _
        rw [← Real.rpow_natCast ((p i : ℝ) ^ (-Real.sqrt 2)),
            ← Real.rpow_mul hppos, mul_comm, Real.rpow_mul hppos, Real.rpow_natCast]
      simp_rw [hterm]
      rw [← finset_prod_rpow_eq Finset.univ (fun i => (p i : ℝ) ^ (expVec n i))
        (fun i _ => pow_nonneg (Nat.cast_nonneg _) _)]
      have hcast : (∏ i : Fin k, (p i : ℝ) ^ (expVec n i)) = (n : ℝ) := by
        have h := congrArg (fun t : ℕ => (t : ℝ)) (hfactor n hn)
        simpa [Nat.cast_prod, Nat.cast_pow] using h.symm
      rw [hcast, Real.rpow_neg (Nat.cast_nonneg n), one_div]
    rw [← hreal]
    simp only [w, Complex.ofReal_prod, Complex.ofReal_pow]
  let P : MvPolynomial (Fin k) ℚ :=
    (∑ n ∈ A, MvPolynomial.monomial (expVec n) (1 : ℚ)) -
    (∑ n ∈ B, MvPolynomial.monomial (expVec n) (1 : ℚ))
  have hP_eval : MvPolynomial.aeval w P = 0 := by
    simp only [P, map_sub, map_sum]
    rw [Finset.sum_congr rfl (fun n hn => haeval_mon n (Finset.mem_union_left B hn)),
        Finset.sum_congr rfl (fun n hn => haeval_mon n (Finset.mem_union_right A hn))]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hsum, sub_self]
  have hP_ne : P ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := hAne
    intro hP0
    have hcoeff0 : MvPolynomial.coeffAddMonoidHom (expVec a₀) P = 0 := by rw [hP0, map_zero]
    have hcoeffA : MvPolynomial.coeffAddMonoidHom (expVec a₀)
        (∑ n ∈ A, MvPolynomial.monomial (expVec n) (1 : ℚ)) = 1 := by
      rw [map_sum]
      have : ∀ n ∈ A, MvPolynomial.coeffAddMonoidHom (expVec a₀)
          (MvPolynomial.monomial (expVec n) (1 : ℚ)) = if n = a₀ then 1 else 0 := by
        intro n hn
        simp only [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial]
        by_cases hna : n = a₀
        · subst hna; simp
        · have hne : expVec n ≠ expVec a₀ := fun heq =>
            hna (hexpVec_inj (Finset.mem_union_left B hn) (Finset.mem_union_left B ha₀) heq)
          simp [hne, hna]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' A a₀]
      simp [ha₀]
    have hcoeffB : MvPolynomial.coeffAddMonoidHom (expVec a₀)
        (∑ n ∈ B, MvPolynomial.monomial (expVec n) (1 : ℚ)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial]
      have hne : expVec n ≠ expVec a₀ := by
        intro heq
        have hna : n = a₀ :=
          hexpVec_inj (Finset.mem_union_right A hn) (Finset.mem_union_left B ha₀) heq
        exact Finset.disjoint_left.mp hdisj ha₀ (hna ▸ hn)
      simp [hne]
    have hcoeff1 : MvPolynomial.coeffAddMonoidHom (expVec a₀) P = 1 := by
      rw [show P = (∑ n ∈ A, MvPolynomial.monomial (expVec n) (1 : ℚ)) -
          (∑ n ∈ B, MvPolynomial.monomial (expVec n) (1 : ℚ)) from rfl,
        map_sub, hcoeffA, hcoeffB, sub_zero]
    linarith
  exact hP_ne (algebraicIndependent_iff.mp hind_w P hP_eval)

end F382.Mathoverflow516043
