import Mathlib

namespace Split04
open Finset
set_option maxHeartbeats 500000

/-- A binomial multiplied by a reverse table. On a five-cycle the four
    homogeneous edges already propagate zero in both directions. -/
theorem edge {K : Type*} [Field K] {a b x y : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a*x + b*y = 0) : x = 0 ↔ y = 0 := by
  constructor
  · intro hx
    rw [hx,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hb
  · intro hy
    rw [hy,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ha

theorem cycle {K : Type*} [Field K] {a b x₀ x₁ x₂ x₃ x₄ : K}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : a*x₀ + b*x₁ = 0) (h₂ : a*x₁ + b*x₂ = 0)
    (h₃ : a*x₂ + b*x₃ = 0) (h₄ : a*x₃ + b*x₄ = 0)
    (hn : ¬(x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0)) :
    x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ x₄ ≠ 0 := by
  have h01 := edge ha hb h₁
  have h12 := edge ha hb h₂
  have h23 := edge ha hb h₃
  have h34 := edge ha hb h₄
  tauto

/-- Summing valuations round a full line contradicts the known
    opposite-coset minimum. -/
theorem cost {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℤ) (σ : Equiv.Perm I) (d r : ℤ)
    (h : ∀ i, a i + b (σ i) = d) (hr : ∀ i, r ≤ a i + b i) :
    r ≤ d := by
  have h' := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  have hr' := sum_le_sum (s := univ) (fun i _ => hr i)
  rw [sum_add_distrib, Equiv.sum_comp σ b] at h'
  rw [sum_add_distrib, h'] at hr'
  simp only [sum_const, card_univ, nsmul_eq_mul] at hr'
  exact le_of_mul_le_mul_left hr' (by positivity)

theorem pivot (m p q r : ℤ) (h : p+q = r) (hp : m ≤ p)
    (hlo : r ≤ m+q) : m = p ∧ m+q = r := by omega

theorem joint_gap (a b g r : ℤ) (hg : 2*(a+b) ≤ g) (hr : 2*g ≤ r)
    (ha : 0 < a) (hb : 0 < b) : 4*(a+b) ≤ r ∧ 8 ≤ r := by omega

/-- Small sumset step after Kneser's theorem and parity of the
    number of ordered representations in a group of odd order. -/
theorem quotient_growth (n m d : ℤ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hk : 2*n-1 ≤ d) (hp : (m+1)*d ≤ n*n+n) :
    2*m < n := by
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_left hk (show 0 ≤ m+1 by omega)
  nlinarith [mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ 2*m-n by omega)]

#print axioms edge
#print axioms cycle
#print axioms cost
#print axioms pivot
#print axioms joint_gap
#print axioms quotient_growth
end Split04
