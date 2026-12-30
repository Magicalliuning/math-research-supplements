import Mathlib.Tactic

namespace ExtensionProduct
open Finset Real

/-- The pointwise entropy bound in natural logarithms. -/
theorem single (d y a r b : ℝ)
    (hd : 0 < d) (hy : 0 < y) (ha : 0 < a)
    (hr : 0 < r) (hb : 0 < b) (step : d ≤ a*y) :
    log r - log b ≤ log a + (r/d-1) + (y/b-1) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hr hd)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hb)
  have h3 := Real.log_le_log hd step
  rw [Real.log_div hr.ne' hd.ne'] at h1
  rw [Real.log_div hy.ne' hb.ne'] at h2
  rw [Real.log_mul ha.ne' hy.ne'] at h3
  linarith

/-- d is the number of one-point extensions. p is the root law
induced by picking a uniformly random ordered extension. -/
theorem weighted {I : Type*} (S : Finset I) (p d y a : I → ℝ) (r b : ℝ)
    (hr : 0 < r) (hb : 0 < b)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (pos : ∀ i ∈ S, 0 < d i ∧ 0 < y i ∧ 0 < a i)
    (step : ∀ i ∈ S, d i ≤ a i*y i)
    (mass : ∑ i ∈ S, p i = 1)
    (ex : ∑ i ∈ S, p i * (r/d i) ≤ 1)
    (link : ∑ i ∈ S, p i * (y i/b) = 1) :
    log r - log b ≤ ∑ i ∈ S, p i * log (a i) := by
  have h : ∑ i ∈ S, p i * (log r-log b) ≤
      ∑ i ∈ S, p i * (log (a i) + (r/d i-1) + (y i/b-1)) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hd,hy,ha⟩ := pos i hi
    exact mul_le_mul_of_nonneg_left (single _ _ _ _ _ hd hy ha hr hb (step i hi)) (hp i hi)
  rw [← sum_mul, mass, one_mul] at h
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib] at h
  linarith

/-- Iterate the ratio inequality until the first zero continuation. -/
theorem chain (R A : ℕ → ℝ) (n : ℕ)
    (lower : ∀ i, 1 ≤ A i)
    (step : ∀ i < n, R i ≤ A i*(1+R (i+1)))
    (last : R n = 0) :
    R 0 ≤ (n : ℝ) * ∏ i ∈ range n, A i := by
  induction n generalizing R A with
  | zero => simpa using le_of_eq last
  | succ n ih =>
    have l : ∀ i, 1 ≤ A (i+1) := fun i => lower _
    have f := ih (fun i => R (i+1)) (fun i => A (i+1)) l
      (fun i hi => step (i+1) (by omega)) last
    have pos : (1:ℝ) ≤ ∏ i ∈ range n, A (i+1) :=
      by
        have p : ∀ m : ℕ, (1:ℝ) ≤ ∏ i ∈ range m, A (i+1) := by
          intro m
          induction m with
          | zero => simp
          | succ m hm =>
            rw [prod_range_succ]
            exact one_le_mul_of_one_le_of_one_le hm (l m)
        exact p n
    rw [prod_range_succ', Nat.cast_succ]
    have h := step 0 (by omega)
    have m := mul_le_mul_of_nonneg_left (add_le_add pos f)
      (show 0 ≤ A 0 by linarith [lower 0])
    simp only [zero_add] at m h
    linarith

/-- Extra entropy charged by a fraction of exceptional roots. -/
theorem exceptional (L T eps : ℝ) (ht : 0 ≤ T)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ eps) (hl : 0 ≤ L) :
    (1-p)*T+p*L ≤ T+eps*L := by
  nlinarith

#print axioms single
#print axioms weighted
#print axioms chain
#print axioms exceptional
end ExtensionProduct
