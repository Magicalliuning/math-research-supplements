import Escape

/-!
# Metamathematical Barrier for `F02.Criterion`

Every cutoff witness eliminating `F02.Obstruction c B X p` for all primes `p ∈ (P, X]`
forces EVERY prime `p ∈ (P, X]` (in particular every `p ∈ (max P (X/2), X]`) to admit
a prime of the form `p * r - c` with `r ≤ X` (hence `< 2 * p^2`).

Because `Forced c X p k` includes `(p * k - c).Prime ∧ k ≤ X`, any prime `p ≤ X`
having no prime `p * r - c` with `r ≤ X` satisfies `Clear c B p X` vacuously and makes
`{k // Forced c X p k}` empty, so the matching injection exists vacuously and
`Obstruction c B X p` holds.
-/

namespace F02.Barrier

theorem obstruction_of_no_small_prime {c B X p : ℕ}
    (hp : p.Prime) (hpX : p ≤ X)
    (hno : ∀ r ≤ X, ¬ (p * r - c).Prime) :
    F02.Obstruction c B X p := by
  refine ⟨hp, hpX, ?_, ?_⟩
  · intro r hr hpr
    exact (hno r hr hpr).elim
  · refine ⟨fun k => (hno k.val k.property.2.1 k.property.2.2.1).elim, ?_, ?_⟩
    · intro a
      exact (hno a.val a.property.2.1 a.property.2.2.1).elim
    · intro a
      exact (hno a.val a.property.2.1 a.property.2.2.1).elim

/-- `F02.Criterion c` implies that for arbitrarily large `X`, every prime `p ∈ (P, X]`
has a prime `p * r - c` with `r ≤ X` (so for `p ∈ (X/2, X]`, a prime `≡ -c [MOD p]`
strictly below `2 * p^2` — a Linnik-exponent-2 barrier). -/
theorem criterion_implies_linnik2 {c : ℕ} (hc : F02.Criterion c) :
    ∃ P : ℕ, ∀ M : ℕ, ∃ X ≥ M, ∀ p : ℕ, p.Prime → P < p → p ≤ X →
      ∃ r ≤ X, (p * r - c).Prime := by
  obtain ⟨B, P, hgood⟩ := hc
  refine ⟨P, fun M => ?_⟩
  obtain ⟨X, hXM, hnone⟩ := hgood M
  refine ⟨X, hXM, fun p hp hPp hpX => ?_⟩
  by_contra h
  push Not at h
  exact hnone p hPp (obstruction_of_no_small_prime hp hpX h)

/-- Dyadic corollary: for arbitrarily large `X`, every prime `p ∈ (max P (X/2), X]`
has a prime `q = p * r - c` with `q < 2 * p^2` (and `q + c = p * r`). -/
theorem criterion_implies_dyadic_subquadratic {c : ℕ} (hc : F02.Criterion c) :
    ∃ P : ℕ, ∀ M : ℕ, ∃ X ≥ M, ∀ p : ℕ, p.Prime → max P (X / 2) < p → p ≤ X →
      ∃ r : ℕ, (p * r - c).Prime ∧ p * r - c < 2 * p * p := by
  obtain ⟨P, h⟩ := criterion_implies_linnik2 hc
  refine ⟨P, fun M => ?_⟩
  obtain ⟨X, hXM, hX⟩ := h M
  refine ⟨X, hXM, fun p hp hlo hpX => ?_⟩
  have hPp : P < p := lt_of_le_of_lt (le_max_left _ _) hlo
  have hhalf : X / 2 < p := lt_of_le_of_lt (le_max_right _ _) hlo
  obtain ⟨r, hrX, hpr⟩ := hX p hp hPp hpX
  refine ⟨r, hpr, ?_⟩
  have hXlt : X < 2 * p := by omega
  have hpr_lt : p * r < 2 * p * p := by
    calc p * r ≤ p * X := Nat.mul_le_mul_left p hrX
      _ < p * (2 * p) := Nat.mul_lt_mul_of_pos_left hXlt hp.pos
      _ = 2 * p * p := by ring
  omega

end F02.Barrier

#print axioms F02.Barrier.criterion_implies_linnik2
#print axioms F02.Barrier.criterion_implies_dyadic_subquadratic
