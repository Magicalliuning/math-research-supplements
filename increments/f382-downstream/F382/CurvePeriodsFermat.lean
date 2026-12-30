module

public import F382.BetaIntegral
public import F382.CurvePeriodsPi
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace F382.CurvePeriods

open scoped Real Complex Topology
open Filter IntermediateField KaehlerDifferential MvPolynomial MeasureTheory

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ### Part 3: Smooth Fermat curve chart `A_m = ℚ̄[X, Y, Z]/(Y^m + X^m - 1, Y Z - 1)` -/

private noncomputable def relFermat (m : ℕ) : Fin 2 → MvPolynomial (Fin 3) ℚ̄ :=
  ![MvPolynomial.X 1 ^ m + MvPolynomial.X 0 ^ m - 1, MvPolynomial.X 1 * MvPolynomial.X 2 - 1]

private noncomputable abbrev IFermat (m : ℕ) : Ideal (MvPolynomial (Fin 3) ℚ̄) :=
  Ideal.span (Set.range (relFermat m))

private abbrev AFermat (m : ℕ) : Type := MvPolynomial (Fin 3) ℚ̄ ⧸ IFermat m

private noncomputable def submersiveFermat (m : ℕ) (hm : 0 < m) :
    Algebra.SubmersivePresentation ℚ̄ (AFermat m) (Fin 3) (Fin 2) where
  toGenerators := Algebra.Generators.naive (R := ℚ̄) (I := IFermat m)
  relation := relFermat m
  span_range_relation_eq_ker := (generators_naive_ker_eq (IFermat m)).symm
  map := ![1, 2]
  map_inj := by decide
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    let P : Algebra.PreSubmersivePresentation ℚ̄ (AFermat m) (Fin 3) (Fin 2) :=
      { toGenerators := Algebra.Generators.naive (R := ℚ̄) (I := IFermat m)
        relation := relFermat m
        span_range_relation_eq_ker := (generators_naive_ker_eq (IFermat m)).symm
        map := ![1, 2]
        map_inj := by decide }
    have h00 : P.jacobiMatrix 0 0 = (m : MvPolynomial (Fin 3) ℚ̄) * MvPolynomial.X 1 ^ (m - 1) := by
      simp [P, Algebra.PreSubmersivePresentation.jacobiMatrix_apply, relFermat]
    have h01 : P.jacobiMatrix 0 1 = MvPolynomial.X 2 := by
      simp [P, Algebra.PreSubmersivePresentation.jacobiMatrix_apply, relFermat]
    have h10 : P.jacobiMatrix 1 0 = 0 := by
      simp [P, Algebra.PreSubmersivePresentation.jacobiMatrix_apply, relFermat]
    have h11 : P.jacobiMatrix 1 1 = MvPolynomial.X 1 := by
      simp [P, Algebra.PreSubmersivePresentation.jacobiMatrix_apply, relFermat]
    have hdet : P.jacobiMatrix.det = (m : MvPolynomial (Fin 3) ℚ̄) * MvPolynomial.X 1 ^ m := by
      rw [Matrix.det_fin_two, h00, h01, h10, h11, mul_zero, sub_zero, mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hm]
    change IsUnit (Ideal.Quotient.mk (IFermat m) P.jacobiMatrix.det)
    rw [hdet, map_mul, map_pow, map_natCast]
    have hYZ : Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 1) *
        Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 2) = 1 := by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (IFermat m)), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨1, rfl⟩
    have hm_ne : (m : ℚ̄) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hu : IsUnit (m : AFermat m) := by
      simpa only [map_natCast] using
        IsUnit.map (algebraMap ℚ̄ (AFermat m)) (isUnit_iff_ne_zero.mpr hm_ne)
    exact hu.mul ((IsUnit.of_mul_eq_one _ hYZ).pow m)

private lemma evalFermat_aux (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : 0 < 1 - (1 / 2 : ℝ) * s ^ m) :
    let x := (alphaFermat m * s : ℂ)
    let y := (((1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ)) : ℝ) : ℂ)
    let z := (((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ)
    y ^ m + x ^ m - 1 = 0 ∧ y * z - 1 = 0 := by
  intro x y z
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hy_pow : ((1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ))) ^ m = 1 - (1 / 2 : ℝ) * s ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    have : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp [hmR]
    rw [this, Real.rpow_one]
  have hx_pow : (alphaFermat m * s) ^ m = (1 / 2 : ℝ) * s ^ m := by
    rw [mul_pow, alphaFermat_pow m hm]
  have hyz : (1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ)) *
      (1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  constructor
  · have : y ^ m + x ^ m - 1 =
        ((((1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ))) ^ m + (alphaFermat m * s) ^ m - 1 : ℝ) : ℂ) := by
      simp only [x, y]; push_cast; rfl
    rw [this, hy_pow, hx_pow]
    norm_cast; ring
  · have : y * z - 1 =
        (((1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ)) *
          (1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) - 1 : ℝ) : ℂ) := by
      simp only [y, z]; push_cast; rfl
    rw [this, hyz]
    simp

private noncomputable def evalFermat (m : ℕ) (hm : 0 < m) (s : ℝ) : AFermat m →ₐ[ℚ̄] ℂ :=
  if hs : 0 < 1 - (1 / 2 : ℝ) * s ^ m then
    Ideal.Quotient.liftₐ (IFermat m)
      (MvPolynomial.aeval
        ![(alphaFermat m * s : ℂ),
          (((1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ)) : ℝ) : ℂ),
          (((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ)])
      (by
        intro p hp
        have hrel := evalFermat_aux m hm s hs
        have hsub : IFermat m ≤ RingHom.ker (MvPolynomial.aeval
            ![(alphaFermat m * s : ℂ),
              (((1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ)) : ℝ) : ℂ),
              (((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ)]).toRingHom := by
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          match i with
          | 0 => simpa [relFermat] using hrel.1
          | 1 => simpa [relFermat] using hrel.2
        exact hsub hp)
  else
    Ideal.Quotient.liftₐ (IFermat m) (MvPolynomial.aeval ![0, 1, 1]) (by
      intro p hp
      have hsub : IFermat m ≤ RingHom.ker (MvPolynomial.aeval (![0, 1, 1] : Fin 3 → ℂ)).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        match i with
        | 0 => simp [relFermat, zero_pow hm.ne']
        | 1 => simp [relFermat]
      exact hsub hp)

private lemma evalFermat_mk_of_pos (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hs : 0 < 1 - (1 / 2 : ℝ) * s ^ m) (p : MvPolynomial (Fin 3) ℚ̄) :
    evalFermat m hm s (Ideal.Quotient.mk (IFermat m) p) =
      MvPolynomial.aeval
        ![(alphaFermat m * s : ℂ),
          (((1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ)) : ℝ) : ℂ),
          (((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ)] p := by
  simp only [evalFermat, dite_eq_left hs]
  rfl

lemma betaIntegral_self_mem_curvePeriodField (m : ℕ) (hm : 2 ≤ m) :
    Complex.betaIntegral (1 / (m : ℂ)) (1 / (m : ℂ)) ∈ F382.Upstream.curvePeriodField := by
  have hm0 : 0 < m := by omega
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 ℚ̄ (AFermat m) :=
    (submersiveFermat m hm0).isStandardSmoothOfRelativeDimension
      (by simp [Algebra.Presentation.dimension])
  have hsm : Algebra.Smooth ℚ̄ (AFermat m) := by
    have : Algebra.IsStandardSmooth ℚ̄ (AFermat m) :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
    infer_instance
  have hnt : Nontrivial (AFermat m) := (evalFermat m hm0 0).toRingHom.domain_nontrivial
  have hrank : Module.rankAtStalk (R := AFermat m) Ω[AFermat m⁄ℚ̄] = 1 :=
    rankAtStalk_eq_one_of_standardSmooth
  let U : Set ℝ := {s : ℝ | 0 < 1 - (1 / 2 : ℝ) * s ^ m}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul (continuous_pow m)))
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun s hs => by
    have hle : s ^ m ≤ 1 := pow_le_one₀ hs.1 hs.2
    show 0 < 1 - (1 / 2 : ℝ) * s ^ m
    linarith
  have hcontdiff_U : ∀ f : AFermat m, ContDiffOn ℝ 1 (fun s : ℝ => evalFermat m hm0 s f) U := by
    intro f
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Set.EqOn (fun s : ℝ => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) (MvPolynomial.C a)))
          (fun _ => (a : ℂ)) U := fun s hs => by
        dsimp only
        rw [evalFermat_mk_of_pos m hm0 s hs, MvPolynomial.aeval_C]; rfl
      exact contDiffOn_const.congr this
    | add p q hp hq =>
      have : (fun s : ℝ => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) (p + q))) =
          (fun s => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) p)) +
          (fun s => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) q)) := by
        ext s; simp [map_add]
      rw [this]
      exact hp.add hq
    | mul_X p i hp =>
      have : (fun s : ℝ => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) (p * MvPolynomial.X i))) =
          (fun s => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) p)) *
          (fun s => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) (MvPolynomial.X i))) := by
        ext s; simp [map_mul]
      rw [this]
      refine hp.mul ?_
      have hg_cd : ContDiffOn ℝ 1 (fun s : ℝ => 1 - (1 / 2 : ℝ) * s ^ m) U :=
        (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow m))).contDiffOn
      match i with
      | 0 =>
        have hEq : Set.EqOn (fun s : ℝ => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 0)))
            (fun s : ℝ => ((alphaFermat m * s : ℝ) : ℂ)) U := fun s hs => by
          dsimp only
          rw [evalFermat_mk_of_pos m hm0 s hs, MvPolynomial.aeval_X]; push_cast; rfl
        exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffOn.congr hEq
      | 1 =>
        have hEq : Set.EqOn (fun s : ℝ => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 1)))
            (fun s : ℝ => (((1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ)) : ℝ) : ℂ)) U := fun s hs => by
          dsimp only
          rw [evalFermat_mk_of_pos m hm0 s hs, MvPolynomial.aeval_X]; rfl
        have hrpow : ContDiffOn ℝ 1 (fun s : ℝ => (1 - (1 / 2 : ℝ) * s ^ m) ^ (1 / (m : ℝ))) U :=
          hg_cd.rpow_const_of_ne (fun s hs => hs.ne')
        exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hrpow).congr hEq
      | 2 =>
        have hEq : Set.EqOn (fun s : ℝ => evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 2)))
            (fun s : ℝ => (((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ)) U := fun s hs => by
          dsimp only
          rw [evalFermat_mk_of_pos m hm0 s hs, MvPolynomial.aeval_X]; rfl
        have hrpow : ContDiffOn ℝ 1 (fun s : ℝ => (1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ)))) U :=
          hg_cd.rpow_const_of_ne (fun s hs => hs.ne')
        exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hrpow).congr hEq
  have hend0 : ∀ f : AFermat m, evalFermat m hm0 0 f ∈ ℚ̄ := by
    intro f
    have h0U : (0 : ℝ) ∈ U := hIcc_sub ⟨le_refl 0, by norm_num⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [evalFermat_mk_of_pos m hm0 0 h0U, MvPolynomial.aeval_C]
      exact a.2
    | add p q hp hq => simpa [map_add] using add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      match i with
      | 0 =>
        rw [evalFermat_mk_of_pos m hm0 0 h0U, MvPolynomial.aeval_X]
        simp
      | 1 =>
        rw [evalFermat_mk_of_pos m hm0 0 h0U, MvPolynomial.aeval_X]
        simp [zero_pow hm0.ne']
      | 2 =>
        rw [evalFermat_mk_of_pos m hm0 0 h0U, MvPolynomial.aeval_X]
        simp [zero_pow hm0.ne']
  have hend1 : ∀ f : AFermat m, evalFermat m hm0 1 f ∈ ℚ̄ := by
    intro f
    have h1U : (1 : ℝ) ∈ U := hIcc_sub ⟨by norm_num, le_refl 1⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [evalFermat_mk_of_pos m hm0 1 h1U, MvPolynomial.aeval_C]
      exact a.2
    | add p q hp hq => simpa [map_add] using add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      match i with
      | 0 =>
        rw [evalFermat_mk_of_pos m hm0 1 h1U, MvPolynomial.aeval_X]
        simpa [alphaFermat] using rpow_two_mem_Qbar m hm0
      | 1 =>
        rw [evalFermat_mk_of_pos m hm0 1 h1U, MvPolynomial.aeval_X]
        have hval : (1 - (1 / 2 : ℝ) * (1 : ℝ) ^ m) ^ (1 / (m : ℝ)) = (2 : ℝ) ^ (-(1 / (m : ℝ))) := by
          rw [one_pow, mul_one, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num]
          rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        change (((1 - (1 / 2 : ℝ) * (1 : ℝ) ^ m) ^ (1 / (m : ℝ)) : ℝ) : ℂ) ∈ ℚ̄
        rw [hval]
        exact rpow_two_mem_Qbar m hm0
      | 2 =>
        rw [evalFermat_mk_of_pos m hm0 1 h1U, MvPolynomial.aeval_X]
        have hval : (1 - (1 / 2 : ℝ) * (1 : ℝ) ^ m) ^ (-(1 / (m : ℝ))) = (2 : ℝ) ^ (1 / (m : ℝ)) := by
          rw [one_pow, mul_one, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num]
          rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
        change (((1 - (1 / 2 : ℝ) * (1 : ℝ) ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ) ∈ ℚ̄
        rw [hval]
        exact rpow_two_pos_mem_Qbar m hm0
  let I_val : ℂ := ∫ s in (0 : ℝ)..1,
    ((((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ) ^ (m - 1)) * (alphaFermat m : ℂ)
  have hImem : I_val ∈ F382.Upstream.curvePeriodField := by
    apply IntermediateField.subset_adjoin
    refine ⟨AFermat m, inferInstance, inferInstance, hsm, evalFermat m hm0, hrank,
      fun f => ((hcontdiff_U f).mono hIcc_sub).continuousOn,
      ⟨1, fun k => (k : ℝ), by norm_num, by norm_num, fun i hi => by
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        exact ⟨by norm_num, fun f => by simpa using (hcontdiff_U f).mono hIcc_sub⟩⟩,
      hend0, hend1,
      [[(Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 2) ^ (m - 1),
         Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 0))]],
      ?_⟩
    simp only [F382.Upstream.iteratedIntegral, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_one]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hsU : s ∈ U := hIcc_sub hs
    have hZ : evalFermat m hm0 s (Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 2) ^ (m - 1)) =
        (((1 - (1 / 2 : ℝ) * s ^ m) ^ (-(1 / (m : ℝ))) : ℝ) : ℂ) ^ (m - 1) := by
      rw [map_pow, evalFermat_mk_of_pos m hm0 s hsU, MvPolynomial.aeval_X]; rfl
    have hderiv : deriv (fun u : ℝ => evalFermat m hm0 u (Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 0))) s =
        (alphaFermat m : ℂ) := by
      have hev : (fun u : ℝ => evalFermat m hm0 u (Ideal.Quotient.mk (IFermat m) (MvPolynomial.X 0))) =ᶠ[𝓝 s]
          (fun u : ℝ => (alphaFermat m : ℂ) * (u : ℂ)) := by
        filter_upwards [hU_open.mem_nhds hsU] with u hu
        rw [evalFermat_mk_of_pos m hm0 u hu, MvPolynomial.aeval_X]; rfl
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun u : ℝ => (alphaFermat m : ℂ) * (u : ℂ)) ((alphaFermat m : ℂ) * 1) s :=
        (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).const_mul (alphaFermat m : ℂ)
      simpa using hd.deriv
    rw [hZ, hderiv]
  rw [← real_beta_integral_eq m hm]
  have h2m : ((2 * m : ℝ) : ℂ) ∈ F382.Upstream.curvePeriodField := by
    have : ((2 * m : ℝ) : ℂ) = algebraMap ℚ̄ ℂ (⟨((2 * m : ℚ) : ℂ),
      IntermediateField.algebraMap_mem ℚ̄ (2 * m : ℚ)⟩ : ℚ̄) := by
      push_cast; rfl
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  exact mul_mem h2m hImem

/-! ### Part 5: `Γ(1/4)^4` and `Γ(1/3)^3` belong to `curvePeriodField` -/

lemma gamma_one_div_four_pow_four_mem_curvePeriodField :
    ((Real.Gamma (1 / 4) ^ 4 : ℝ) : ℂ) ∈ F382.Upstream.curvePeriodField := by
  have hB : Complex.betaIntegral (1 / 4 : ℂ) (1 / 4 : ℂ) ∈ F382.Upstream.curvePeriodField := by
    simpa using betaIntegral_self_mem_curvePeriodField 4 (by omega)
  have hBeq : Complex.betaIntegral (1 / 4 : ℂ) (1 / 4 : ℂ) =
      ((Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (1 / 4) (1 / 4) (by norm_num) (by norm_num)]
    have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
    have h12 : (1 / 4 : ℂ) + (1 / 4 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, h14, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
    push_cast
    ring
  rw [hBeq] at hB
  have hsq := mul_mem hB hB
  have hmul := mul_mem hsq pi_mem_curvePeriodField
  have heq : (((Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi : ℝ) : ℂ) *
      ((Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi : ℝ) : ℂ)) * (Real.pi : ℂ) =
      ((Real.Gamma (1 / 4) ^ 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [hsqrt_ne]
    all_goals nlinarith [Real.sq_sqrt hpi_pos.le]
  rwa [heq] at hmul

lemma gamma_one_div_three_pow_three_mem_curvePeriodField :
    ((Real.Gamma (1 / 3) ^ 3 : ℝ) : ℂ) ∈ F382.Upstream.curvePeriodField := by
  have hB : Complex.betaIntegral (1 / 3 : ℂ) (1 / 3 : ℂ) ∈ F382.Upstream.curvePeriodField := by
    simpa using betaIntegral_self_mem_curvePeriodField 3 (by omega)
  have hBeq : Complex.betaIntegral (1 / 3 : ℂ) (1 / 3 : ℂ) =
      ((Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (1 / 3) (1 / 3) (by norm_num) (by norm_num)]
    have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; rfl
    have h23 : (1 / 3 : ℂ) + (1 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by norm_num
    rw [h23, h13, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    ring
  rw [hBeq] at hB
  have hrefl : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have h2 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
    rw [h1, h2, Real.sin_pi_div_three] at h
    rw [h]
    field_simp
  have h2_mem : (2 : ℂ) ∈ F382.Upstream.curvePeriodField := by
    have : (2 : ℂ) = algebraMap ℚ̄ ℂ (⟨2, IntermediateField.algebraMap_mem ℚ̄ (2 : ℚ)⟩ : ℚ̄) := by simp
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have hsqrt3_mem : (Real.sqrt 3 : ℂ) ∈ F382.Upstream.curvePeriodField :=
    IntermediateField.algebraMap_mem _ (⟨(Real.sqrt 3 : ℂ), sqrt_three_mem_Qbar⟩ : ℚ̄)
  have hcomb : (((2 : ℂ) * (Real.pi : ℂ)) / (Real.sqrt 3 : ℂ)) *
      ((Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3) : ℝ) : ℂ) ∈ F382.Upstream.curvePeriodField :=
    mul_mem (div_mem (mul_mem h2_mem pi_mem_curvePeriodField) hsqrt3_mem) hB
  have heq : (((2 : ℂ) * (Real.pi : ℂ)) / (Real.sqrt 3 : ℂ)) *
      ((Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3) : ℝ) : ℂ) =
      ((Real.Gamma (1 / 3) ^ 3 : ℝ) : ℂ) := by
    have hG23_ne : Real.Gamma (2 / 3) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
    have : (((2 : ℂ) * (Real.pi : ℂ)) / (Real.sqrt 3 : ℂ)) *
        ((Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3) : ℝ) : ℂ) =
        (((2 * Real.pi / Real.sqrt 3) * (Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, ← hrefl]
    congr 1
    field_simp [hG23_ne]

  rwa [heq] at hcomb

end F382.CurvePeriods
