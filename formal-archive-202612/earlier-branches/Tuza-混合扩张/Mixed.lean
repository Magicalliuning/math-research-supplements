import Mathlib.Tactic

/- Conditional finite sum and numerical consequences of the packing
and covering inequalities in the accompanying note. -/
namespace Mixed
open Finset

theorem saturated (k p n t : ℤ) (lb : 2*k+1 ≤ 2*p+1+t)
    (cap : t ≤ 2*n) (fails : p+n < k) :
    n = k-p-1 ∧ t = 2*n := by omega

theorem pair_test (k n t : ℤ) (lb : 2*k+1 ≤ 7+t)
    (cap : t ≤ 2*n) (pack : 2+n ≤ k) :
    2+n = k ∨ (2+n = k-1 ∧ t = 2*n) := by omega

theorem no_reuse (k n : ℤ)
    (lift : 2+n ≤ k) (save : 2 ≤ 4 - 2*((k-1)-n)) : 2+n = k := by
  omega

theorem paid_atom (b a t n r : ℤ) (before : a = 2*b)
    (extend : a ≤ t+r) (hered : t ≤ 2*n)
    (exact : 2*(b-n) = r) : t = 2*n ∧ a = t+r ∧ Even r := by
  refine ⟨by omega, by omega, b-n, ?_⟩
  omega

variable {ι : Type}

theorem sum_rigid (I : Finset ι) (f g : ι → ℤ)
    (le : ∀ i ∈ I, f i ≤ g i) (rev : ∑ i ∈ I, g i ≤ ∑ i ∈ I, f i) :
    ∀ i ∈ I, f i = g i := by
  intro i hi
  have h := le i hi
  by_contra ne
  have strict : ∑ j ∈ I, f j < ∑ j ∈ I, g j :=
    Finset.sum_lt_sum le ⟨i,hi,by omega⟩
  omega

/-- The components need not cover all original triangles. -/
theorem all_pieces (I : Finset ι) (p n r : ι → ℤ) (P N R : ℤ)
    (old : ∑ i ∈ I, p i = P) (newpack : ∑ i ∈ I, n i ≤ N)
    (marks : ∑ i ∈ I, r i ≤ R)
    (cost : ∀ i ∈ I, 2*(p i - n i) ≤ r i)
    (loss : R ≤ 2*(P-N)) :
    (∑ i ∈ I, r i = R) ∧ (∑ i ∈ I, n i = N) ∧
      ∀ i ∈ I, 2*(p i-n i) = r i := by
  have eq : ∑ i ∈ I, 2*(p i - n i) = 2*(P-∑ i ∈ I, n i) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, old]
  have le := Finset.sum_le_sum cost
  exact ⟨by omega, by omega, sum_rigid I (fun i => 2*(p i-n i)) r cost (by omega)⟩

/-- Passing through a common set preserves exact covering on each piece. -/
theorem stable_split (I : Finset ι) (b p t : ι → ℤ) (k : ℤ)
    (sum : ∑ i ∈ I, b i = k)
    (upper : ∀ i ∈ I, p i ≤ b i)
    (lower : ∀ i ∈ I, b i ≤ p i)
    (hered : ∀ i ∈ I, t i ≤ 2 * p i)
    (cover : 2*k ≤ ∑ i ∈ I, t i) :
    ∀ i ∈ I, t i = 2*b i := by
  apply sum_rigid
  · intro i hi
    have := lower i hi
    have := upper i hi
    have := hered i hi
    omega
  · rw [← Finset.mul_sum, sum]
    exact cover

theorem separator_parity (p q a b r : ℤ)
    (before : a = 2*p) (after : b = 2*q)
    (paid : a = b+r) : Even r := by
  exact ⟨p-q,by omega⟩

theorem cut_contradiction (I : Finset ι) (b t : ι → ℤ) (k v : ℤ)
    (sum : ∑ i ∈ I, b i = k)
    (part : ∀ i ∈ I, t i ≤ 2*b i)
    (glue : v ≤ ∑ i ∈ I, t i) : v ≤ 2*k := by
  have h := Finset.sum_le_sum part
  rw [← Finset.mul_sum, sum] at h
  exact glue.trans h

theorem triple_branch (k n t : ℤ)
    (lb : 2*k+1 ≤ 9+t) (cap : t ≤ 2*n) (drop : n < k-3) :
    n = k-4 ∧ t = 2*n := by omega

theorem leave_bound (p r : ℤ) (size : 3*p+r = 45)
    (odd : 5 ≤ r) : p ≤ 13 ∧ (p=13 → r=6) := by omega

theorem triangle_in_leave (a b c others : ℤ) (count : a+b+c+others = 12)
    (other : 7 ≤ others) (da : Odd a)
    (db : Odd b) (dc : Odd c) : ¬ (2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c) := by
  obtain ⟨i,hi⟩ := da
  obtain ⟨j,hj⟩ := db
  obtain ⟨l,hl⟩ := dc
  omega

theorem price (m : ℕ) :
    2 * (13*(m+1)) = (20+19*m) + (6+7*m) := by omega

theorem all_avoidance (k t : ℕ) (pos : 0 < k)
    (ext : k ≤ (t-1)/2) : 2*k < t := by omega

#print axioms saturated
#print axioms pair_test
#print axioms no_reuse
#print axioms paid_atom
#print axioms sum_rigid
#print axioms all_pieces
#print axioms stable_split
#print axioms separator_parity
#print axioms cut_contradiction
#print axioms triple_branch
#print axioms leave_bound
#print axioms triangle_in_leave
#print axioms price
#print axioms all_avoidance
end Mixed
