import Mathlib

namespace Split04
open Finset
set_option maxHeartbeats 600000

/-- Over either residue field, inversion of fifth roots acts as a
    Frobenius power on sums with prime-field coefficients. -/
theorem frobenius_zero {K : Type*} [Field K] (x y : K) (p : ℕ)
    (he : y = x^(p^2)) (h : x*y = 0) : x = 0 := by
  by_contra hne
  exact (mul_ne_zero hne (he.symm ▸ pow_ne_zero _ hne)) h

/-- Two roots and the diagonal and trace moments force the
    characteristic to divide the cardinality plus two. -/
theorem two_colours {K I : Type*} [Field K] [Fintype I]
    (f : I → K) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hf : ∀ i, f i = x ∨ f i = y)
    (ht : ∑ i, f i = 0) (hs : ∑ i, (f i)^2 = 2*x*y) :
    (Fintype.card I : K)+2 = 0 := by
  have hh (i : I) : (f i)^2 = (x+y)*f i - x*y := by
    rcases hf i with h|h <;> rw [h] <;> ring
  have g := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  rw [sum_sub_distrib, ← mul_sum, ht, sum_const, card_univ, nsmul_eq_mul, hs] at g
  apply (mul_eq_zero.mp (show ((Fintype.card I : K)+2)*(x*y) = 0 from ?_)).resolve_right
    (mul_ne_zero hx hy)
  linear_combination g

/-- Pair-count lower bound on a fixed projective direction. -/
theorem coset_pairs (a : Fin 5 → ℕ) (hn : 8 ≤ ∑ i, a i) :
    3 ≤ ∑ i, (a i).choose 2 := by
  have h1 (j : ℕ) : j ≤ j.choose 2 + 1 := by
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      omega
  have hb := sum_le_sum (s := univ) (fun i _ => h1 (a i))
  rw [sum_add_distrib] at hb
  simp at hb
  omega

theorem small_card (n u : ℕ) (hn : 6 ≤ n) (hu : n-1 ≤ u)
    (hpair : 8 ≤ n → u ≤ 6) (hp : 2 ∣ n+2 ∨ 13 ∣ n+2) : n = 6 := by
  omega

theorem odd_bins (n : Fin 12 → ℕ)
    (ho : ∀ i, Odd (n i)) (hs : ∑ i, n i = 15) : False := by
  choose t ht using ho
  have h := sum_congr (s₁ := univ) rfl (fun i _ => ht i)
  rw [sum_add_distrib, ← mul_sum, hs] at h
  simp at h
  omega

theorem large_bins (n : Fin 12 → ℕ)
    (hp : ∀ i, 1 ≤ n i) (hs : ∑ i, n i = 15) :
    (∑ i, if 2 ≤ n i then n i else 0) ≤ 6 := by
  have hh (i : Fin 12) : (if 2 ≤ n i then n i else 0) + 2 ≤ 2*n i := by
    have := hp i
    split <;> omega
  have g := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib, ← mul_sum, hs] at g
  simp at g
  omega

theorem same_pairs (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (h : j+k = 6)
    (he : 2 ∣ j) : 7 ≤ j.choose 2 + k.choose 2 := by
  have : (j=2 ∧ k=4) ∨ (j=4 ∧ k=2) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

#print axioms frobenius_zero
#print axioms two_colours
#print axioms coset_pairs
#print axioms small_card
#print axioms odd_bins
#print axioms large_bins
#print axioms same_pairs
end Split04
