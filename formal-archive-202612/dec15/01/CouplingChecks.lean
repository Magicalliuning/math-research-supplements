import Mathlib

/- Standalone checks for the scalar and finite-array steps of the accompanying notes.
   No import of the conjecture and no assumption that the conjecture is true. -/
namespace E86Coupling
open Finset
variable {ι : Type*}

theorem retention_value (d r : ℝ) (h : d * r ^ 3 = 1) :
    r - d * r ^ 4 / 4 = 3 * r / 4 := by
  linear_combination -r / 4 * h

theorem weighted_bound (s : Finset ι) (q b l : ι → ℝ)
    (hq : ∀ i ∈ s, 0 < q i) (hb : ∑ i ∈ s, q i * b i ^ 2 ≤ 1) :
    (∑ i ∈ s, l i * b i) ^ 2 ≤ ∑ i ∈ s, l i ^ 2 / q i := by
  let u := fun i => l i / Real.sqrt (q i)
  let v := fun i => Real.sqrt (q i) * b i
  have huv : (∑ i ∈ s, u i * v i) = ∑ i ∈ s, l i * b i := by
    refine sum_congr rfl ?_
    intro i hi
    have hp := (Real.sqrt_pos.mpr (hq i hi)).ne'
    dsimp [u,v]
    field_simp
  have hv : ∑ i ∈ s, v i ^ 2 ≤ 1 := by
    refine le_trans (le_of_eq ?_) hb
    refine sum_congr rfl ?_
    intro i hi
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (hq i hi).le]
  rw [← huv]
  refine le_trans (sum_mul_sq_le_sq_mul_sq s u v) ?_
  refine le_trans (mul_le_of_le_one_right (sum_nonneg (fun i _ => sq_nonneg (u i))) hv) ?_
  refine le_of_eq (sum_congr rfl ?_)
  intro i hi
  dsimp [u]
  rw [div_pow, Real.sq_sqrt (hq i hi).le]

theorem cube_root_sum (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hs : s.Nonempty) :
    (∑ i ∈ s, x i)^3 ≤ (s.card : ℝ)^2 * ∑ i ∈ s, (x i)^3 := by
  let t : ℝ := (∑ i ∈ s, x i) / (s.card : ℝ)
  have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have h0 : 0 ≤ t := div_nonneg (sum_nonneg hx) hn.le
  have ht : (∑ i ∈ s, x i) = (s.card : ℝ) * t := (mul_div_cancel₀ _ hn.ne').symm
  have h : (∑ i ∈ s, (3*t^2*x i - 2*t^3)) ≤ ∑ i ∈ s, x i^3 := by
    apply sum_le_sum
    intro i hi
    have hpos := mul_nonneg (sq_nonneg (x i - t)) (by linarith [hx i hi] : 0 ≤ x i + 2*t)
    linarith
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ht] at h
  rw [ht]
  have ha : (s.card : ℝ) * t^3 ≤ ∑ i ∈ s, x i^3 := by linarith
  simpa only [mul_pow, ← mul_assoc, ← pow_succ] using
    mul_le_mul_of_nonneg_left ha (sq_nonneg (s.card : ℝ))

/-- Two parity classes, with only the pivot row paying a parity error. -/
theorem parity_product (a b c u v w z : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (huc : a+c ≤ u) (hvc : a-c ≤ v) (hb : 2*b ≤ w+z) (h1 : w+z ≤ 2) :
    max a 0 * max b 0 ≤ (u*w+v*z)/2 + |c| := by
  have ht : 2 * max b 0 ≤ w+z := by
    rcases le_total b 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; exact hb
  have ha : max a 0 ≤ u + |c| :=
    max_le (by linarith [neg_le_abs c]) (by linarith [abs_nonneg c])
  have ha' : max a 0 ≤ v + |c| :=
    max_le (by linarith [le_abs_self c]) (by linarith [abs_nonneg c])
  linarith [mul_le_mul_of_nonneg_left ht (le_max_right a 0),
    mul_le_mul_of_nonneg_right ha hw, mul_le_mul_of_nonneg_right ha' hz,
    mul_le_mul_of_nonneg_left h1 (abs_nonneg c)]

/-- A finite pivot argument. T i j denotes the surviving score of row j after i pivots. -/
theorem pivot_budget (K : ℕ) (a e : ℝ) (W : ℕ → ℝ) (T : ℕ → ℕ → ℝ)
    (he : 0 ≤ e) (hw : W 0 = 1) (hend : 0 ≤ W K)
    (hstart : ∀ j < K, a ≤ T 0 j)
    (hpay : ∀ i < K, T i i ≤ W i - W (i+1))
    (hdrop : ∀ j < K, ∀ i < j, T i j - T (i+1) j ≤ 2*e) :
    (K : ℝ) * (a - 2*K*e) ≤ 1 := by
  have step : ∀ j ∈ range K, a - 2*K*e ≤ W j - W (j+1) := by
    intro j hj
    have hjk := mem_range.mp hj
    have hsum : (∑ i ∈ range j, (T i j - T (i+1) j)) ≤ ∑ _i ∈ range j, 2*e :=
      sum_le_sum (fun i hi => hdrop j hjk i (mem_range.mp hi))
    rw [sum_range_sub' (fun i => T i j), sum_const, card_range, nsmul_eq_mul] at hsum
    have hjr : (j:ℝ) ≤ K := by exact_mod_cast hjk.le
    linarith [hpay j hjk,hstart j hjk,mul_le_mul_of_nonneg_right hjr he]
  have h := sum_le_sum step
  rw [sum_range_sub' W, sum_const, card_range, nsmul_eq_mul, hw] at h
  linarith

def bit (b : Bool) : ℤ := if b then 1 else 0
def sign (b : Bool) : ℤ := if b then -1 else 1

/-- For a real cross spectrum, the vanishing total is supplied by disjointness.
    The signed mass on unsplit frequencies is covered by the negative part on
    the split ones, then by single-axis separation from an arbitrary anchor. -/
theorem anchor_cover {κ : Type*} (s : Finset ι) (r : Finset κ)
    (cross : ι → ℝ) (X : ι → κ → Bool) (anchor : ι → Bool)
    (tot : ∑ i ∈ s, cross i = 0)
    (split : ι → Prop) [DecidablePred split]
    (cover : ∀ i ∈ s, split i → ∃ k ∈ r, X i k ≠ anchor i) :
    (∑ i ∈ s, if split i then 0 else cross i) ≤
      ∑ k ∈ r, ∑ i ∈ s, if X i k ≠ anchor i then max (-cross i) 0 else 0 := by
  rw [sum_comm]
  calc
    _ = ∑ i ∈ s, ((if split i then 0 else cross i) - cross i) := by
      rw [sum_sub_distrib, tot, sub_zero]
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro i hi
      have nn : ∀ k ∈ r, 0 ≤ (if X i k ≠ anchor i then max (-cross i) 0 else 0) := by
        intro k _
        split_ifs <;> simp
      by_cases h : split i
      · obtain ⟨k,hk,hne⟩ := cover i hi h
        refine le_trans ?_ (single_le_sum nn hk)
        simp [h,hne]
      · simpa [h] using sum_nonneg nn

/-- Exact diagonal correction for all exchangeable pairs, via a finite sum of squares. -/
theorem pair_diagonal (s : Finset ι) (X : ι → ℝ) (p q n : ℝ)
    (h1 : ∑ i ∈ s, X i = (s.card : ℝ)*n*p)
    (h2 : ∑ i ∈ s, X i ^ 2 = (s.card : ℝ)*n*(p+(n-1)*q))
    (hs : s.Nonempty) (hn : 0 < n) : n*p^2 ≤ p+(n-1)*q := by
  have h : 0 ≤ ∑ i ∈ s, (X i ^ 2 - 2*n*p*X i + (n*p)^2) := by
    apply sum_nonneg
    intro i _
    nlinarith [sq_nonneg (X i - n*p)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, sum_const, nsmul_eq_mul] at h
  have hc : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  apply le_of_mul_le_mul_left _ (mul_pos hc hn)
  linarith

/-- An odd binary rectangle has a nonzero projection on *all four* Walsh masks. -/
theorem odd_four_masks (x y z w r s : Bool) (h : (x ^^ y ^^ z ^^ w) = true) :
    1 ≤ (bit x + sign r * bit y + sign s * bit z + sign r * sign s * bit w)^2 := by
  revert h
  cases x <;> cases y <;> cases z <;> cases w <;> cases r <;> cases s <;> decide

/-- Sampling two distinct labels. The diagonal correction is kept. -/
theorem rare_pair_obstruction (n p q : ℝ) (hn : 32 ≤ n)
    (hp : 1/16 ≤ p) (hq : q ≤ 1/512)
    (hsecond : n*p^2 ≤ p + (n-1)*q) : False := by
  have h1 : 0 ≤ (p-1/16)*(p+1/16) := mul_nonneg (by linarith) (by linarith)
  have h2 : (n-1)*q ≤ (n-1)*(1/512) :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) h1, sq_nonneg (p-1/16)]

#print axioms retention_value
#print axioms weighted_bound
#print axioms cube_root_sum
#print axioms parity_product
#print axioms pivot_budget
#print axioms anchor_cover
#print axioms pair_diagonal
#print axioms odd_four_masks
#print axioms rare_pair_obstruction
end E86Coupling
