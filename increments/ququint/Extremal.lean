import Variation
import Rows

/-!
# The energy question restricted to a second-order test
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintMinimum
open QuquintDeficit

/-- No minimization over other states is part of this test. -/
structure Test (ψ : F2 → ℂ) : Prop where
  unit : IsNormalized ψ
  small : QuquintFrame.window ψ
  graph : ∀ Q, sym Q → axis ψ ≤ ∑ v ∈ S, W ψ v (Q v)
  twice : ∀ Q R, sym Q → sym R → axis ψ ≤ ∑ v ∈ S, W ψ (Q v) (R (Q v) - v)
  critical : ∀ η, slope ψ η = 4 * purity ψ * tangent ψ η
  positive : ∀ η, purity ψ * (6 * (tangent ψ η)^2 + 4 * mass η) ≤ curvature ψ η

theorem passes {ψ} (hs : Selected ψ) : Test ψ :=
  ⟨hs.unit, hs.small, hs.graph, hs.twice, fun η => (variations hs η).1,
    fun η => (variations hs η).2⟩

/-- The remaining test is over states passing the conditions above, and
only over directions with a strictly positive diagonal margin. -/
def RowBound : Prop :=
  ∀ ψ, Test ψ → ∀ u ∈ S, 0 < d ψ u → 0 < d ψ u + d ψ (u+u) →
    min (2*d ψ u) (d ψ u + d ψ (u+u)) ≤ 625/24 * residual ψ

/-- A sufficient local row estimate. The converse is not asserted. -/
theorem sufficient (h : RowBound) :
    ∀ ψ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ := by
  rw [QuquintMinimum.exact]
  rintro ⟨ψ,hψ⟩
  obtain ⟨u,hu,h₁,h₂⟩ := deficitPair ψ hψ.unit
  have ht := hψ.below
  have hr := residual_nonneg ψ
  have bound := h ψ (passes hψ) u hu (by linarith) (by linarith)
  rcases min_le_iff.mp bound with ha | hb <;> linarith

/-- This version is an equivalence. It keeps the total signed margin. -/
theorem extremal :
    (∀ ψ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ) ↔
    ∀ ψ, Test ψ → 2 * (∑ u ∈ S, d ψ u) ≤ 625 * residual ψ := by
  constructor
  · intro h ψ hs
    linarith only [h ψ hs.unit, QuquintDeficit.identity ψ hs.unit]
  · intro h
    rw [QuquintMinimum.exact]
    rintro ⟨ψ,hs⟩
    linarith only [hs.below, h ψ (passes hs), QuquintDeficit.identity ψ hs.unit]
end QuquintMinimum
