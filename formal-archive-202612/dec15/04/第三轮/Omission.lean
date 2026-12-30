import Mathlib
namespace Cut04
open Finset
set_option maxHeartbeats 600000

/-- Off-diagonal product relation in logarithmic coordinates.
  Both index maps are permutations on each row and fix the diagonal.
  No diagonal equation is assumed. -/
theorem offdiag_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℝ) (a b : ι → Equiv.Perm ι)
    (ha : ∀ i, a i i = i) (hb : ∀ i, b i i = i)
    (h : ∀ i j, i ≠ j → g i + g j = f (a i j) + f (b i j)) (i k : ι) :
    ((Fintype.card ι : ℝ)-2)*(g i-g k) = -2*(f i-f k) := by
  have hh (x y : ι) : g x + g y =
      f (a x y) + f (b x y) + if x = y then 2*(g x-f x) else 0 := by
    by_cases hxy : x = y
    · subst y
      rw [if_pos rfl, ha, hb]
      ring
    · rw [h x y hxy, if_neg hxy, add_zero]
  have hs (x : ι) : (Fintype.card ι : ℝ)*g x + ∑ j, g j =
      (∑ j, f j) + (∑ j, f j) + 2*(g x-f x) := by
    have he := sum_congr (s₁ := univ) rfl (fun j _ => hh x j)
    simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      Equiv.sum_comp (a x) f, Equiv.sum_comp (b x) f, sum_ite_eq, mem_univ,
      if_true] using he
  linarith [hs i, hs k]

/-- For support size > 4 a reshuffle and its inverse force uniformity. -/
theorem bidirectional {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℝ) (a b c d : ι → Equiv.Perm ι)
    (ha : ∀ i, a i i = i) (hb : ∀ i, b i i = i)
    (hc : ∀ i, c i i = i) (hd : ∀ i, d i i = i)
    (h : ∀ i j, i ≠ j → g i + g j = f (a i j) + f (b i j))
    (h' : ∀ i j, i ≠ j → f i + f j = g (c i j) + g (d i j))
    (hn : 4 < Fintype.card ι) (i k : ι) : f i = f k ∧ g i = g k := by
  have hh := offdiag_difference f g a b ha hb h i k
  have hh' := offdiag_difference g f c d hc hd h' i k
  have hn' : (4:ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hs : g i - g k + (f i - f k) = 0 := by
    apply mul_left_cancel₀ (show (Fintype.card ι : ℝ) ≠ 0 by linarith)
    linarith
  have ht : g i - g k - (f i - f k) = 0 := by
    apply mul_left_cancel₀ (show (Fintype.card ι : ℝ) - 4 ≠ 0 by linarith)
    linarith
  constructor <;> linarith

/-- A row of a Hermitian rank-one matrix can be reconstructed without
    assuming that any given coordinate is nonzero. The denominator is a
    selected off-diagonal slot of the actual support. -/
theorem recover (xi xj xk : ℂ) (hj : xj ≠ 0) (hk : xk ≠ 0) :
    (xi * star xj) * (xk * star xi) / (xk * star xj) = xi * star xi := by
  rw [div_eq_iff (mul_ne_zero hk (by simpa using hj : star xj ≠ 0))]
  ring

/-- Multiplication along a pair of permuted copies of the support.
    This argument works with an unknown normalization. -/
theorem edge_product {ι : Type*} [Fintype ι] (f : ι → ℂ)
    (a b : Equiv.Perm ι) (c : ℂ) (h : ∀ i, f i * star (f i) = c) :
    ∏ i, f (a i) * star (f (b i)) = c^Fintype.card ι := by
  have hs := prod_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [prod_mul_distrib, prod_const, card_univ] at hs
  rw [prod_mul_distrib, Equiv.prod_comp a f, Equiv.prod_comp b (fun i => star (f i))]
  exact hs

theorem odd_real_weight {m : ℕ} (hm : Odd m) (a b : ℝ) (h : a^m = b^m) :
    a = b := hm.strictMono_pow.injective h

#print axioms offdiag_difference
#print axioms bidirectional
#print axioms recover
#print axioms edge_product
#print axioms odd_real_weight
end Cut04
