import OMAReductions.R_oeis_a000961_R2_H2_R1

/-! The product lost by subtracting one from every factor is bounded by the sum
of the products obtained by deleting one factor. This holds for any finite set
of positive natural numbers. -/

open Finset

private theorem product_bound (T : Finset ℕ) (hp : ∀ r ∈ T, 0 < r) :
    (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hT (r : ℕ) (hr : r ∈ T) : 0 < r := hp r (mem_insert_of_mem hr)
    have comparison : (∏ r ∈ T, ((r : ℤ) - 1)) ≤ ∏ r ∈ T, (r : ℤ) := by
      apply Finset.prod_le_prod
      · intro r hr
        have h : (0 : ℤ) < r := by exact_mod_cast hT r hr
        omega
      · intro r hr
        omega
    have sum_step :
        (∑ r ∈ insert x T, ∏ q ∈ (insert x T).erase r, (q : ℤ)) =
          (∏ r ∈ T, (r : ℤ)) + (x : ℤ) * ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
      rw [sum_insert hx, erase_insert hx, Finset.mul_sum]
      apply congrArg (_ + ·)
      apply sum_congr rfl
      intro r hr
      have hxr : x ≠ r := fun e => hx (e.symm ▸ hr)
      rw [erase_insert_of_ne hxr, prod_insert (notMem_mono (erase_subset _ _) hx)]
    rw [sum_step, prod_insert hx, prod_insert hx, sub_mul]
    have bound := mul_le_mul_of_nonneg_left (ih hT) (Int.natCast_nonneg x)
    rw [mul_add] at bound
    linarith only [bound, comparison]

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ h
  exact product_bound T (fun r hr => (h r hr).1.pos)
