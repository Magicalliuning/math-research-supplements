module

public import F382.Upstream
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace F382.CurvePeriods

open scoped Real Complex
open IntermediateField KaehlerDifferential MvPolynomial

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ### Part 1: Algebraic elements in `ℚ̄` -/

lemma mem_Qbar_of_isAlgebraic {x : ℂ} (hx : IsAlgebraic ℚ x) : x ∈ ℚ̄ :=
  mem_algebraicClosure_iff.mpr hx

private lemma I_mem_Qbar : Complex.I ∈ ℚ̄ := by
  apply mem_Qbar_of_isAlgebraic
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 2) h0
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
  · simp

lemma sqrt_three_mem_Qbar : (Real.sqrt 3 : ℂ) ∈ ℚ̄ := by
  apply mem_Qbar_of_isAlgebraic
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (3 : ℚ), ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 2) h0
    simp [Polynomial.coeff_X_pow] at hcoeff
  · have hsq : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    simp [hsq]

lemma rpow_two_mem_Qbar (m : ℕ) (hm : 0 < m) :
    (((2 : ℝ) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ) ∈ ℚ̄ := by
  apply mem_Qbar_of_isAlgebraic
  refine ⟨Polynomial.C (2 : ℚ) * Polynomial.X ^ m - 1, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff m) h0
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hm.ne'] at hcoeff
  · have hpow : ((2 : ℝ) ^ (-(1 / (m : ℝ)))) ^ m = (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hexp : -(1 / (m : ℝ)) * (m : ℝ) = -1 := by field_simp [hmR]
      rw [hexp, Real.rpow_neg_one]
    have hpowC : ((((2 : ℝ) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ)) ^ m = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, hpow]
      push_cast; rfl
    rw [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X, hpowC]
    norm_num

lemma rpow_two_pos_mem_Qbar (m : ℕ) (hm : 0 < m) :
    (((2 : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) ∈ ℚ̄ := by
  apply mem_Qbar_of_isAlgebraic
  refine ⟨Polynomial.X ^ m - Polynomial.C (2 : ℚ), ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff m) h0
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, hm.ne'] at hcoeff
  · have hpow : ((2 : ℝ) ^ (1 / (m : ℝ))) ^ m = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hexp : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp [hmR]
      rw [hexp, Real.rpow_one]
    have hpowC : ((((2 : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) ^ m = 2 := by
      rw [← Complex.ofReal_pow, hpow]
      push_cast; rfl
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hpowC]
    norm_num

/-! ### Part 2: `π ∈ curvePeriodField` via `A = ℚ̄[X, Z]/(XZ - 1)` -/

private noncomputable def relPi : Fin 1 → MvPolynomial (Fin 2) ℚ̄ :=
  fun _ => MvPolynomial.X 0 * MvPolynomial.X 1 - 1

private noncomputable abbrev IPi : Ideal (MvPolynomial (Fin 2) ℚ̄) :=
  Ideal.span (Set.range relPi)

private abbrev APi : Type := MvPolynomial (Fin 2) ℚ̄ ⧸ IPi

lemma generators_naive_ker_eq {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ̄)) :
    (Algebra.Generators.naive (R := ℚ̄) (I := I)).ker = I := by
  rw [Algebra.Generators.ker_eq_ker_aeval_val]
  have heq : MvPolynomial.aeval (Algebra.Generators.naive (R := ℚ̄) (I := I)).val =
      Ideal.Quotient.mkₐ ℚ̄ I := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Algebra.Generators.naive]
  rw [heq]
  exact Ideal.mk_ker

private noncomputable def submersivePi :
    Algebra.SubmersivePresentation ℚ̄ APi (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.naive (R := ℚ̄) (I := IPi)
  relation := relPi
  span_range_relation_eq_ker := (generators_naive_ker_eq IPi).symm
  map := fun _ => 1
  map_inj := fun a b _ => Subsingleton.elim a b
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have hdet : (Algebra.PreSubmersivePresentation.jacobiMatrix
        { toGenerators := Algebra.Generators.naive (R := ℚ̄) (I := IPi)
          relation := relPi
          span_range_relation_eq_ker := (generators_naive_ker_eq IPi).symm
          map := fun _ => 1
          map_inj := fun a b _ => Subsingleton.elim a b }).det = MvPolynomial.X 0 := by
      rw [Matrix.det_unique]
      simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, relPi]
    rw [hdet]
    have hmul : Ideal.Quotient.mk IPi (MvPolynomial.X 0) *
        Ideal.Quotient.mk IPi (MvPolynomial.X 1) = 1 := by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk IPi), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨0, rfl⟩
    have hmul' : Ideal.Quotient.mk IPi (MvPolynomial.X 1) *
        Ideal.Quotient.mk IPi (MvPolynomial.X 0) = 1 := by
      rw [← map_mul, mul_comm, map_mul]; exact hmul
    exact ⟨⟨Ideal.Quotient.mk IPi (MvPolynomial.X 0), Ideal.Quotient.mk IPi (MvPolynomial.X 1),
      hmul, hmul'⟩, rfl⟩

private noncomputable def evalPi (s : ℝ) : APi →ₐ[ℚ̄] ℂ :=
  Ideal.Quotient.liftₐ IPi
    (MvPolynomial.aeval ![Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I),
      Complex.exp (-((s : ℂ) * (Real.pi : ℂ) * Complex.I))])
    (by
      intro p hp
      have hsub : IPi ≤ RingHom.ker (MvPolynomial.aeval
          ![Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I),
            Complex.exp (-((s : ℂ) * (Real.pi : ℂ) * Complex.I))]).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨_, rfl⟩
        simp [relPi, ← Complex.exp_add]
      exact hsub hp)

private lemma evalPi_mk (s : ℝ) (p : MvPolynomial (Fin 2) ℚ̄) :
    evalPi s (Ideal.Quotient.mk IPi p) =
      MvPolynomial.aeval ![Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I),
        Complex.exp (-((s : ℂ) * (Real.pi : ℂ) * Complex.I))] p :=
  rfl

lemma rankAtStalk_eq_one_of_standardSmooth {A : Type} [CommRing A] [Algebra ℚ̄ A]
    [Nontrivial A] [Algebra.IsStandardSmoothOfRelativeDimension 1 ℚ̄ A] :
    Module.rankAtStalk (R := A) Ω[A⁄ℚ̄] = 1 := by
  have : Algebra.IsStandardSmooth ℚ̄ A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have hrank : Module.rank A Ω[A⁄ℚ̄] = 1 :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
  have hfin : Module.finrank A Ω[A⁄ℚ̄] = 1 := by
    simpa [Module.finrank] using congrArg Cardinal.toNat hrank
  ext p
  simp [Module.rankAtStalk_eq_finrank_of_free, hfin]

lemma pi_mem_curvePeriodField : (Real.pi : ℂ) ∈ F382.Upstream.curvePeriodField := by
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 ℚ̄ APi :=
    submersivePi.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  have hsm : Algebra.Smooth ℚ̄ APi := by
    have : Algebra.IsStandardSmooth ℚ̄ APi :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
    infer_instance
  have hnt : Nontrivial APi := (evalPi 0).toRingHom.domain_nontrivial
  have hrank : Module.rankAtStalk (R := APi) Ω[APi⁄ℚ̄] = 1 :=
    rankAtStalk_eq_one_of_standardSmooth
  have hcontdiff_all : ∀ f : APi, ContDiff ℝ 1 (fun s : ℝ => evalPi s f) := by
    intro f
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : (fun s : ℝ => evalPi s (Ideal.Quotient.mk IPi (MvPolynomial.C a))) =
          fun _ => (a : ℂ) := by
        ext s; rw [evalPi_mk, MvPolynomial.aeval_C]; rfl
      rw [this]
      exact contDiff_const
    | add p q hp hq =>
      have : (fun s : ℝ => evalPi s (Ideal.Quotient.mk IPi (p + q))) =
          (fun s => evalPi s (Ideal.Quotient.mk IPi p)) +
          (fun s => evalPi s (Ideal.Quotient.mk IPi q)) := by
        ext s; simp [map_add]
      rw [this]
      exact hp.add hq
    | mul_X p i hp =>
      have : (fun s : ℝ => evalPi s (Ideal.Quotient.mk IPi (p * MvPolynomial.X i))) =
          (fun s => evalPi s (Ideal.Quotient.mk IPi p)) *
          (fun s => evalPi s (Ideal.Quotient.mk IPi (MvPolynomial.X i))) := by
        ext s; simp [map_mul]
      rw [this]
      refine hp.mul ?_
      match i with
      | 0 =>
        have hX0 : (fun s : ℝ => evalPi s (Ideal.Quotient.mk IPi (MvPolynomial.X 0))) =
            fun s : ℝ => Complex.exp ((s : ℂ) * (Real.pi : ℂ) * Complex.I) := by
          ext s; rw [evalPi_mk, MvPolynomial.aeval_X]; rfl
        rw [hX0]
        exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const).cexp
      | 1 =>
        have hX1 : (fun s : ℝ => evalPi s (Ideal.Quotient.mk IPi (MvPolynomial.X 1))) =
            fun s : ℝ => Complex.exp (-((s : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
          ext s; rw [evalPi_mk, MvPolynomial.aeval_X]; rfl
        rw [hX1]
        exact (((Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const).neg).cexp
  have hend0 : ∀ f : APi, evalPi 0 f ∈ ℚ̄ := by
    intro f
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [evalPi_mk, MvPolynomial.aeval_C]
      exact a.2
    | add p q hp hq => simpa [map_add] using add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      match i with
      | 0 =>
        rw [evalPi_mk, MvPolynomial.aeval_X]
        simp
      | 1 =>
        rw [evalPi_mk, MvPolynomial.aeval_X]
        simp
  have hend1 : ∀ f : APi, evalPi 1 f ∈ ℚ̄ := by
    intro f
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [evalPi_mk, MvPolynomial.aeval_C]
      exact a.2
    | add p q hp hq => simpa [map_add] using add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      match i with
      | 0 =>
        rw [evalPi_mk, MvPolynomial.aeval_X]
        have : Complex.exp (((1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I) = -1 := by
          simp [Complex.exp_pi_mul_I]
        change Complex.exp (((1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I) ∈ ℚ̄
        rw [this]; exact neg_mem (one_mem ℚ̄)
      | 1 =>
        rw [evalPi_mk, MvPolynomial.aeval_X]
        have : Complex.exp (-(((1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I)) = -1 := by
          simp [Complex.exp_neg, Complex.exp_pi_mul_I]
        change Complex.exp (-(((1 : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I)) ∈ ℚ̄
        rw [this]; exact neg_mem (one_mem ℚ̄)
  have hpiI : (Real.pi : ℂ) * Complex.I ∈ F382.Upstream.curvePeriodField := by
    apply IntermediateField.subset_adjoin
    refine ⟨APi, inferInstance, inferInstance, hsm, evalPi, hrank,
      fun f => (hcontdiff_all f).continuous.continuousOn,
      ⟨1, fun k => (k : ℝ), by norm_num, by norm_num, fun i hi => by
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        exact ⟨by norm_num, fun f => (hcontdiff_all f).contDiffOn⟩⟩,
      hend0, hend1,
      [[(Ideal.Quotient.mk IPi (MvPolynomial.X 1), Ideal.Quotient.mk IPi (MvPolynomial.X 0))]],
      ?_⟩
    simp only [F382.Upstream.iteratedIntegral, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_one]
    have hintegrand : ∀ s : ℝ,
        evalPi s (Ideal.Quotient.mk IPi (MvPolynomial.X 1)) *
          deriv (fun u : ℝ => evalPi u (Ideal.Quotient.mk IPi (MvPolynomial.X 0))) s =
        (Real.pi : ℂ) * Complex.I := by
      intro s
      have hX0 : (fun u : ℝ => evalPi u (Ideal.Quotient.mk IPi (MvPolynomial.X 0))) =
          fun u : ℝ => Complex.exp ((u : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
        ext u; rw [evalPi_mk, MvPolynomial.aeval_X]; simp [mul_assoc]
      have hderiv : HasDerivAt
          (fun u : ℝ => Complex.exp ((u : ℂ) * ((Real.pi : ℂ) * Complex.I)))
          (Complex.exp ((s : ℂ) * ((Real.pi : ℂ) * Complex.I)) * ((Real.pi : ℂ) * Complex.I)) s := by
        have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * ((Real.pi : ℂ) * Complex.I))
            ((1 : ℂ) * ((Real.pi : ℂ) * Complex.I)) s :=
          (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).mul_const _
        simpa [one_mul] using hlin.cexp
      rw [hX0, hderiv.deriv]
      have hX1 : evalPi s (Ideal.Quotient.mk IPi (MvPolynomial.X 1)) =
          Complex.exp (-((s : ℂ) * ((Real.pi : ℂ) * Complex.I))) := by
        rw [evalPi_mk, MvPolynomial.aeval_X]; simp [mul_assoc]
      rw [hX1, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    simp_rw [hintegrand]
    simp
  have hI : Complex.I ∈ F382.Upstream.curvePeriodField :=
    IntermediateField.algebraMap_mem _ (⟨Complex.I, I_mem_Qbar⟩ : ℚ̄)
  have hpi : ((Real.pi : ℂ) * Complex.I) / Complex.I ∈ F382.Upstream.curvePeriodField :=
    div_mem hpiI hI
  simpa [mul_div_cancel_right₀ _ Complex.I_ne_zero] using hpi

end F382.CurvePeriods
