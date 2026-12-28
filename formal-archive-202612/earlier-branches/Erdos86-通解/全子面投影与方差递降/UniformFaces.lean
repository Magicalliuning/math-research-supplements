import Mathlib.Tactic

/- Finite ingredients in the simultaneous restriction argument.
The Gaussian construction and graph interpretation are in the note. -/
namespace E86UniformFaces
open Finset
noncomputable section

/-- A product row after projection to a set of free bits. -/
theorem row_sum {ι : Type*} (s : Finset ι) (q : ℝ) :
    (∑ t ∈ s.powerset, q ^ t.card) = (1+q)^s.card := by
  classical
  simpa [add_comm] using (Finset.prod_add (fun _ : ι => q) (fun _ => (1:ℝ)) s).symm

/-- A larger Hamming weight at each realized word only decreases the row sum. -/
theorem pivot_bound {ι : Type*} (s : Finset ι) (q : ℝ) (h : 0 ≤ q) (hq : q ≤ 1)
    (dist : Finset ι → ℕ) (hd : ∀ t ∈ s.powerset, t.card ≤ dist t) :
    (∑ t ∈ s.powerset, q ^ dist t) ≤ (1+q)^s.card := by
  rw [← row_sum s q]
  exact sum_le_sum fun t ht => pow_le_pow_of_le_one h hq (hd t ht)

/-- Quadratic form bound for a symmetric covariance with small absolute row sums. -/
theorem covariance {ι : Type*} [Fintype ι] (c : ι → ι → ℝ)
    (hc : ∀ i j, c i j = c j i) (R : ℝ) (hr : ∀ i, ∑ j, |c i j| ≤ R)
    (u : ι → ℝ) :
    (∑ i, ∑ j, c i j * u i * u j) ≤ R * ∑ i, (u i)^2 := by
  have h : (∑ i, ∑ j, |c i j| * (u i)^2) ≤ R * ∑ i, (u i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have h' : (∑ i, ∑ j, |c i j| * (u j)^2) ≤ R * ∑ i, (u i)^2 := by
    rw [sum_comm]
    convert h using 1
    congr 1
    funext j
    apply sum_congr rfl
    intro i _
    rw [hc i j]
  have g : (∑ i, ∑ j, 2 * (c i j * u i * u j)) ≤
      ∑ i, ∑ j, (|c i j| * (u i)^2 + |c i j| * (u j)^2) := by
    refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
    rcases le_total 0 (c i j) with t|t
    · rw [abs_of_nonneg t]
      nlinarith [mul_nonneg t (sq_nonneg (u i - u j))]
    · rw [abs_of_nonpos t]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg t (sq_nonneg (u i + u j))]
  simp only [← mul_sum, sum_add_distrib] at g
  linarith

theorem label_mass {ι : Type*} [Fintype ι] (p : ι → ℝ) (a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, p i ≤ a) (h : ∑ i, p i = 1) :
    ∑ i, (p i)^2 ≤ a := by
  calc
    _ ≤ ∑ i, a * p i := sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (ha i) (hp i)
    _ = _ := by rw [← mul_sum, h, mul_one]

/-- Only bad translations can distinguish the pasted event from its proxy. -/
theorem transfer {ι : Type*} [Fintype ι] (f g h : ι → ℝ) (t a b : ℝ)
    (hg : |(∑ i, g i) - t| ≤ a) (hc : ∀ i, |f i - g i| ≤ h i)
    (hh : ∑ i, h i ≤ b) : |(∑ i, f i) - t| ≤ a + b := by
  have e : |(∑ i, f i) - ∑ i, g i| ≤ b := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hc i).trans hh)
  linarith [abs_sub_le (∑ i, f i) (∑ i, g i) t]

/-- Change of sampling size in a second moment with diagonal 1. -/
theorem moment_change (n m u : ℝ) (hn : 1 < n) (hm : 0 < m) :
    (1+(m-1)*u)/m - (1+(n-1)*u)/n =
    (n-m)/(m*(n-1))*(1-(1+(n-1)*u)/n) := by
  have h : 0 < n := by linarith
  have h' : 0 < n-1 := by linarith
  field_simp
  ring

/-- Exact variance ledger, with arbitrary probabilities on the child faces. -/
theorem variance_change {ι : Type*} [Fintype ι] (p d b : ι → ℝ) (D B z : ℝ)
    (hp : ∑ i, p i = 1) (hd : ∑ i, p i*d i = D+z) (hb : ∑ i, p i*b i = B) :
    ∑ i, p i*(d i - (b i)^2) =
      D-B^2+z - ∑ i, p i*(b i-B)^2 := by
  have e : ∀ i, p i*(b i-B)^2 =
      p i*(b i)^2 - 2*B*(p i*b i) + B^2*p i := by intro i; ring
  simp only [e, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum, hd, hb, hp]
  ring

/-- Variance at a stopping time from its range and mean. -/
theorem range_variance {ι : Type*} [Fintype ι] (p b : ι → ℝ) (a B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ a)
    (hs : ∑ i, p i = 1) (hm : ∑ i, p i*b i = B) :
    (∑ i, p i*(b i-B)^2) ≤ (a-B)*(B+1) := by
  have h : (∑ i, p i*(b i-B)^2) ≤
      ∑ i, ((a-1-2*B)*(p i*b i) + (a+B^2)*p i) := by
    apply sum_le_sum
    intro i _
    have := mul_nonneg (hp i) (mul_nonneg (sub_nonneg.mpr (hb i).2)
      (by linarith [(hb i).1] : 0 ≤ b i + 1))
    linarith
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs, hm] at h
  linarith

/-- Oscillation across any two chosen faces with a common approximation. -/
theorem oscillation (x y u e : ℝ) (hx : |x-u| ≤ e) (hy : |y-u| ≤ e) :
    |x-y| ≤ 2*e := by
  rw [abs_sub_comm y u] at hy
  linarith [abs_sub_le x u y]

end
end E86UniformFaces

#print axioms E86UniformFaces.row_sum
#print axioms E86UniformFaces.pivot_bound
#print axioms E86UniformFaces.covariance
#print axioms E86UniformFaces.label_mass
#print axioms E86UniformFaces.transfer
#print axioms E86UniformFaces.moment_change
#print axioms E86UniformFaces.variance_change
#print axioms E86UniformFaces.range_variance
#print axioms E86UniformFaces.oscillation
