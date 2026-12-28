import Mathlib

/-! Local checks for the cyclotomic sieve. No claim about the analytic inputs,
prime supply, summability or the H1 assertion is formalized here. -/
namespace A402459.OrderSieve

open Finset

theorem ignores_one {I M : Type} [Fintype I] [DecidableEq I] [CommMonoid M]
    (i : I) (f : (I → Bool) → M)
    (h : ∀ u v, (∀ j, j ≠ i → u j = v j) → f u = f v)
    (hs : ∀ u, f u ^ 2 = 1) :
    ∏ u, f u = 1 := by
  let e := Equiv.funSplitAt i Bool
  rw [← Equiv.prod_comp e.symm f, Fintype.prod_prod_type_right]
  apply prod_eq_one
  intro a _
  rw [Fintype.prod_bool]
  have he : f (e.symm (true,a)) = f (e.symm (false,a)) := by
    apply h
    intro j hj
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  rw [he, ← sq, hs]

theorem all_corners {I M : Type} [Fintype I] [DecidableEq I] [CommMonoid M]
    (f : Finset I → (I → Bool) → M)
    (h : ∀ S u v, (∀ j ∈ S, u j = v j) → f S u = f S v)
    (hs : ∀ S u, f S u ^ 2 = 1) :
    (∏ u, ∏ S, f S u) = ∏ u, f univ u := by
  rw [prod_comm]
  apply prod_eq_single_of_mem (univ : Finset I) (mem_univ _)
  intro S _ hn
  have hex : ∃ i, i ∉ S := by
    by_contra! hall
    exact hn (eq_univ_of_forall hall)
  obtain ⟨i, hi⟩ := hex
  apply ignores_one i _ _ (hs S)
  intro u v hu
  apply h
  intro j hj
  exact hu j (by rintro rfl; contradiction)

theorem corner_failure {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → (I → Bool) → ℤ)
    (h : ∀ S u v, (∀ j ∈ S, u j = v j) → f S u = f S v)
    (hs : ∀ S u, f S u ^ 2 = 1) (he : (∏ u, f univ u) = -1) :
    ∃ u, (∏ S, f S u) ≠ 1 := by
  by_contra! ha
  have ht := (all_corners f h hs).trans he
  simp [ha] at ht

theorem one_root_left (r d : ℕ) (hd : 0 < d) :
    (∑ j ∈ range r, 2^j * d) < 2^r * d := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith

theorem conditional_product {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → ℝ) (g : I → K → ℝ)
    (hf : ∀ i, ∑ j, f i j = 0) :
    (∑ i, ∑ j, ∑ k, f i j * g i k) = 0 := by
  apply sum_eq_zero
  intro i _
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hf, zero_mul]

theorem centered_bound {I : Type} [Fintype I] (u : I → ℝ) (δ : ℝ)
    (hd : 0 ≤ δ) (hu : ∀ i, u i ≤ -δ) :
    (Fintype.card I : ℝ)^2 * δ^2 ≤ (∑ i, u i)^2 := by
  have h := Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ => hu i)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_neg] at h
  rw [← mul_pow]
  have hn : 0 ≤ (Fintype.card I : ℝ) * δ := by positivity
  nlinarith

theorem second_moment (N D ρ e : ℝ) (hn : 0 < N) (hd : 0 < D)
    (h : ρ * (N/(4*D))^2 ≤ N + 2*N^2*e) :
    ρ ≤ 16*D^2*(1/N+2*e) := by
  apply (mul_le_mul_iff_left₀ (show 0 < (N/(4*D))^2 by positivity)).mp
  calc
    _ ≤ N + 2*N^2*e := h
    _ = _ := by
      field_simp
      ring

theorem unit_pair {K : Type} [Field K] (a b c d : K)
    (hs : a+b = c+d) (hr : (a+b)*(c*d) = (c+d)*(a*b))
    (hn : a+b ≠ 0) : a = c ∨ a = d := by
  rw [← hs] at hr
  have hp := mul_left_cancel₀ hn hr
  have he : (a-c)*(a-d) = 0 := by
    linear_combination a * hs + hp
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

#print axioms ignores_one
#print axioms all_corners
#print axioms corner_failure
#print axioms one_root_left
#print axioms conditional_product
#print axioms centered_bound
#print axioms second_moment
#print axioms unit_pair
end A402459.OrderSieve
