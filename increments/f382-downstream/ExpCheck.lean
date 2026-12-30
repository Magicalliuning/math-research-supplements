import F382.Mathoverflow503219
import F382.Mathoverflow516043
import F382.Hilbert7

open F382.Upstream

example (H : FourExponentialsStatement) :
    ∀ t : ℝ, 1 / (2 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (3 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (5 : ℂ) ^ (1 + t * Complex.I : ℂ) ≠ 0 :=
  F382.Mathoverflow503219.mathoverflow_503219_of_four_exponentials H

#print axioms F382.Mathoverflow503219.mathoverflow_503219_of_four_exponentials

example (H : SchanuelStatement) :
    ¬ ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ 0 ∉ A ∧ 0 ∉ B ∧
      (∑ n ∈ A, 1 / (n : ℝ) ^ Real.sqrt 2) = ∑ n ∈ B, 1 / (n : ℝ) ^ Real.sqrt 2 :=
  F382.Mathoverflow516043.not_mathoverflow_516043_of_schanuel H

#print axioms F382.Mathoverflow516043.not_mathoverflow_516043_of_schanuel

example (H : SchanuelStatement)
  (a b : ℂ)
  (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
  (hb : IsAlgebraic ℚ b) (hb' : ∀ q : ℚ, (q : ℂ) ≠ b) :
  ∀ w : ℂ, Complex.exp w = a → Transcendental ℚ (Complex.exp (b * w)) :=
  F382.Hilbert7.hilbert_7th_problem_of_schanuel H a b ha ha0 ha1 hb hb'

#print axioms F382.Hilbert7.hilbert_7th_problem_of_schanuel

example (H : SchanuelStatement)
  (a b : ℝ)
  (ha : IsAlgebraic ℚ a) (ha0 : 0 < a) (ha1 : a ≠ 1)
  (hb : IsAlgebraic ℚ b) (hb' : Irrational b) :
  Transcendental ℚ (a ^ b) :=
  F382.Hilbert7.hilbert_7th_problem_real_of_schanuel H a b ha ha0 ha1 hb hb'

#print axioms F382.Hilbert7.hilbert_7th_problem_real_of_schanuel
