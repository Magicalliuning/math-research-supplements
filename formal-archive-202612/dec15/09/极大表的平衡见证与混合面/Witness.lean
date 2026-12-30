import Mathlib.Tactic
namespace Erdos564Witness
open Finset

/-- Boundary conditions in the fixed-point reduction. -/
theorem clip {p f : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) (l : p = 0 → f ≤ 0)
    (h : p = 1 → 0 ≤ f) (hp : p = max 0 (min 1 (p-f))) : f = 0 := by
  rcases eq_or_lt_of_le lo with e | e
  · have t := l e.symm
    rw [max_def, min_def] at hp
    split_ifs at hp <;> linarith
  rcases eq_or_lt_of_le hi with u | u
  · have t := h u
    rw [max_def, min_def] at hp
    split_ifs at hp <;> linarith
  rw [max_def, min_def] at hp
  split_ifs at hp <;> linarith

/-- Sum the common inclusion measures of a constant-width system. -/
theorem count {ι W : Type*} [Fintype ι] [Fintype W] [DecidableEq ι]
    (A : W → Finset ι) (p : W → ℝ) (d : ℕ) (h : ∀ w, (A w).card = d) :
    (∑ i, ∑ w, if i ∈ A w then p w else 0) = (d : ℝ) * ∑ w, p w := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [← sum_filter]
  have e : univ.filter (fun i => i ∈ A w) = A w := by ext; simp
  rw [e, sum_const, h, nsmul_eq_mul]

theorem balance {p q d : ℝ} (hd : 0 < d) (h : p+q = 1) (he : d*p = d*q) :
    p = 1/2 ∧ q = 1/2 := by
  have eq := mul_left_cancel₀ (ne_of_gt hd) he
  constructor <;> linarith

theorem quarter (p : ℝ) : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]

/-- A single common law gives the bound for every set J. -/
theorem capacity {ι W : Type*} [Fintype ι] [Fintype W] [DecidableEq ι]
    (A : W → Finset ι) (p : W → ℝ) (μ : ι → ℝ) (d b : ℕ) (J : Finset ι)
    (marg : ∀ i, (d : ℝ)*μ i = ∑ w, if i ∈ A w then p w else 0)
    (pos : ∀ w, 0 ≤ p w) (norm : ∑ w, p w = 1)
    (cap : ∀ w, (J ∩ A w).card ≤ b) :
    (d : ℝ) * ∑ i ∈ J, μ i ≤ b := by
  rw [mul_sum]
  simp_rw [marg]
  rw [sum_comm]
  calc
    _ ≤ ∑ w, (b : ℝ)*p w := by
      apply sum_le_sum
      intro w _
      rw [← sum_filter]
      have e : J.filter (fun i => i ∈ A w) = J ∩ A w := by ext; simp
      rw [e, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap w) (pos w)
    _ = _ := by rw [← mul_sum, norm, mul_one]

theorem outer_count (k B s j : ℕ) (h : s+j < k+B) : j ≤ k+B-1-s := by omega

theorem two_pivots {ι : Type*} (D : ι → ι → Bool) (b : Bool)
    (x y : ι) (d : D x y ≠ D y x) (h : D x y = b) (g : D y x = b) : False :=
  d (h.trans g.symm)

#print axioms clip
#print axioms count
#print axioms balance
#print axioms quarter
#print axioms capacity
#print axioms outer_count
#print axioms two_pivots
end Erdos564Witness
