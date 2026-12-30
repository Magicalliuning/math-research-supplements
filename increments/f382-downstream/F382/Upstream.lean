module

public import F382.UpstreamExp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Pinned `openai/math` F382 statement signatures

Re-exports `SchanuelStatement` and `FourExponentialsStatement` from `F382.UpstreamExp`,
and defines verbatim `iteratedIntegral`, `curvePeriodField`, and
`CurvePeriodIrrationalityExponentStatement` from `openai/math`
commit `0a7d702ba75db81ba09de7600adeefcd637588c1` (Lean `v4.34.1`, Mathlib `d13f23b7`).
-/

@[expose] public section

namespace F382.Upstream

open scoped Real Complex
open IntermediateField KaehlerDifferential Filter Polynomial

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- Verbatim `OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral`
(`lean/ComparatorChallenges/CurvePeriodApproximation.lean#L14-L17`). -/
noncomputable def iteratedIntegral {A : Type} (c : ℝ → A → ℂ) :
    List (List (A × A)) → ℝ → ℂ
  | [], _ => 1
  | ω :: l, t => ∫ s in (0 : ℝ)..t,
      (ω.map fun p => c s p.1 * deriv (fun u => c u p.2) s).sum * iteratedIntegral c l s

/-- Verbatim `OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField`
(`lean/ComparatorChallenges/CurvePeriodApproximation.lean#L21-L32`). -/
noncomputable def curvePeriodField : IntermediateField ℚ̄ ℂ :=
  IntermediateField.adjoin ℚ̄ {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ̄ A)
    (_ : Algebra.Smooth ℚ̄ A) (c : ℝ → A →ₐ[ℚ̄] ℂ),
    Module.rankAtStalk (R := A) Ω[A⁄ℚ̄] = 1 ∧
    (∀ f, ContinuousOn (fun s => c s f) (Set.Icc 0 1)) ∧
    (∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i + 1) ∧
        ∀ f, ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i + 1)))) ∧
    (∀ f, c 0 f ∈ ℚ̄) ∧ (∀ f, c 1 f ∈ ℚ̄) ∧
    ∃ l, z = iteratedIntegral (fun s => c s) l 1}

/-- Statement of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`
(`lean/ComparatorChallenges/CurvePeriodApproximation.lean#L37-L39`). -/
def CurvePeriodIrrationalityExponentStatement : Prop :=
  ∀ (ξ : ℝ), (ξ : ℂ) ∈ curvePeriodField → Irrational ξ →
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < n ^ (-w)), (w : EReal)) = 2

end F382.Upstream
