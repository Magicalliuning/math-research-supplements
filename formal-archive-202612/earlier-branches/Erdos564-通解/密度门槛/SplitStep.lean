import Mathlib.Tactic

/-! A conditional-density step used three times in the splitting argument. -/
namespace SplitStep
open Finset
variable {Ω : Type*}

/-- The input and output probabilities can be averaged over the same
contexts. The output guarantee is needed only on contexts of high density. -/
theorem lift_mean (S : Finset Ω) (x y : Ω → ℝ) (q r : ℝ)
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (input : (S.card : ℝ) * (2*q) ≤ ∑ i ∈ S, x i)
    (cap : ∀ i ∈ S, x i ≤ 1) (pos : ∀ i ∈ S, 0 ≤ y i)
    (step : ∀ i ∈ S, q ≤ x i → r ≤ y i) :
    (S.card : ℝ) * (q*r) ≤ ∑ i ∈ S, y i := by
  have u : (∑ i ∈ S, (x i - q)*r) ≤ ∑ i ∈ S, y i := by
    apply sum_le_sum
    intro i hi
    by_cases t : q ≤ x i
    · exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right (cap i hi) hr] :
        (x i - q)*r ≤ r) (step i hi t)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr) (pos i hi)
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at u
  apply le_trans _ u
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  linarith

/-- If k draws from the restricted set have distinct first digits
with probability at least one half, one red position has high mass. -/
theorem red_mass (k x p : ℝ) (hk : 2 ≤ k) (hp : 0 ≤ p)
    (h : x^3 / 2 ≤ (k^3/6)*p) : x^3 ≤ k^3*p := by
  nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ k) 3) hp]

/-- The deficit from the exact 2^h bound for the precoloured clique
cannot be recovered by choosing a third child. -/
theorem binary_cap {I V : Type*} (D : Finset I) (part : I → Finset V)
    (h : ℕ) (children : D.card ≤ 2)
    (bound : ∀ i ∈ D, (part i).card ≤ 2^h) :
    (∑ i ∈ D, (part i).card) ≤ 2^(h+1) := by
  have t : ∑ i ∈ D, (part i).card ≤ ∑ _i ∈ D, 2^h := sum_le_sum bound
  rw [sum_const, smul_eq_mul] at t
  rw [pow_succ, mul_comm]
  exact t.trans (Nat.mul_le_mul_right _ children)

def step (B : ℕ → ℕ) (b : ℕ) : ℕ := b+1+B (b+1)
def cost : ℕ → ℕ → ℕ
  | 0, s => s
  | h+1, s => step (cost h) (step (cost h) (step (cost h) (3*s+3)))

/-- A common branching factor suffices at the root and all three replacements. -/
theorem budget (h s : ℕ) :
    let b := 3*s+3
    let c := step (cost h) b
    let d := step (cost h) c
    s+2 ≤ cost (h+1) s ∧ cost h (b+1) ≤ cost (h+1) s ∧
    cost h (c+1) ≤ cost (h+1) s ∧ cost h (d+1) ≤ cost (h+1) s := by
  simp only [cost, step]
  omega

#print axioms lift_mean
#print axioms red_mass
#print axioms binary_cap
#print axioms budget
end SplitStep
