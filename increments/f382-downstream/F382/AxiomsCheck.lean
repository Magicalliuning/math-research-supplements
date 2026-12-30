module

public import F382.GammaQuarterMeasure
public import F382.Hilbert7
public import F382.Mathoverflow503219
public import F382.Mathoverflow516043

/-!
# Verbatim Signature Cross-Check & Kernel Axiom Audit

Checks definitional type equality against the exact `google-deepmind/formal-conjectures`
declarations and audits `#print axioms` for every theorem.
-/

@[expose] public section

open scoped ENNReal

-- 1. Verbatim `Hilbert7.hilbert_7th_problem`
example (hSchanuel : F382.Upstream.SchanuelStatement)
    (a b : ℂ)
    (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hb : IsAlgebraic ℚ b) (hb' : ∀ q : ℚ, (q : ℂ) ≠ b) :
    ∀ w : ℂ, Complex.exp w = a → Transcendental ℚ (Complex.exp (b * w)) :=
  F382.Hilbert7.hilbert_7th_problem_of_schanuel hSchanuel a b ha ha0 ha1 hb hb'

-- 2. Verbatim `Hilbert7.hilbert_7th_problem_real`
example (hSchanuel : F382.Upstream.SchanuelStatement)
    (a b : ℝ)
    (ha : IsAlgebraic ℚ a) (ha0 : 0 < a) (ha1 : a ≠ 1)
    (hb : IsAlgebraic ℚ b) (hb' : Irrational b) :
    Transcendental ℚ (a ^ b) :=
  F382.Hilbert7.hilbert_7th_problem_real_of_schanuel hSchanuel a b ha ha0 ha1 hb hb'

-- 3. Verbatim `Mathoverflow503219.mathoverflow_503219`
example (h4exp : F382.Upstream.FourExponentialsStatement) :
    ∀ t : ℝ, 1 / (2 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (3 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (5 : ℂ) ^ (1 + t * Complex.I : ℂ) ≠ 0 :=
  F382.Mathoverflow503219.mathoverflow_503219_of_four_exponentials h4exp

-- 4. Verbatim negation of `Mathoverflow516043.mathoverflow_516043`
example (hSchanuel : F382.Upstream.SchanuelStatement) :
    ¬ ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (∑ n ∈ A, 1 / (n : ℝ) ^ Real.sqrt 2) = ∑ n ∈ B, 1 / (n : ℝ) ^ Real.sqrt 2 :=
  F382.Mathoverflow516043.not_mathoverflow_516043_of_schanuel hSchanuel

-- 5. Verbatim `Constant7b.c7b_upper_bound_improved` + headline `C7b ≤ 8`
example (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement) :
    F382.GammaQuarterMeasure.C7b ≤ 8 :=
  F382.GammaQuarterMeasure.c7b_le_eight hCurve

example (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement) :
    F382.GammaQuarterMeasure.C7b < 10 ^ 143 :=
  F382.GammaQuarterMeasure.c7b_upper_bound_improved_of_curvePeriod hCurve

-- 6. Bonus: `μ(Γ(1/3)) ≤ 6`
example (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement) :
    F382.GammaQuarterMeasure.irrationalityExponent (Real.Gamma (1 / 3)) ≤ 6 :=
  F382.GammaQuarterMeasure.irrationalityExponent_gamma_one_div_three_le_six hCurve

-- 7. Bonus: Verbatim `Constant7a.irrationalityExponent_of_algebraic` (Roth's theorem bound)
example (hCurve : F382.Upstream.CurvePeriodIrrationalityExponentStatement)
    {x : ℝ} (hx : IsAlgebraic ℚ x) :
    F382.GammaQuarterMeasure.irrationalityExponent x ≤ 2 :=
  F382.GammaQuarterMeasure.irrationalityExponent_of_algebraic_of_curvePeriod hCurve hx

#print axioms F382.Hilbert7.hilbert_7th_problem_of_schanuel
#print axioms F382.Hilbert7.hilbert_7th_problem_real_of_schanuel
#print axioms F382.Mathoverflow503219.mathoverflow_503219_of_four_exponentials
#print axioms F382.Mathoverflow516043.not_mathoverflow_516043_of_schanuel
#print axioms F382.GammaQuarterMeasure.c7b_le_eight
#print axioms F382.GammaQuarterMeasure.c7b_upper_bound_improved_of_curvePeriod
#print axioms F382.GammaQuarterMeasure.irrationalityExponent_gamma_one_div_three_le_six
#print axioms F382.GammaQuarterMeasure.irrationalityExponent_of_algebraic_of_curvePeriod
#print axioms F382.CurvePeriods.pi_mem_curvePeriodField
#print axioms F382.CurvePeriods.gamma_one_div_four_pow_four_mem_curvePeriodField
#print axioms F382.CurvePeriods.gamma_one_div_three_pow_three_mem_curvePeriodField
