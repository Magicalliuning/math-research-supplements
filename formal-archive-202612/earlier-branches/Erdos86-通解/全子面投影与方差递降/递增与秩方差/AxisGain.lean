import Mathlib.Tactic

/- Algebra used in the density increment and rank argument. -/
namespace E86AxisGain
open Finset
noncomputable section

/-- Selecting the largest r of m conditional direction means forces this bound. -/
theorem top_budget {ι : Type*} [Fintype ι] (p f : ι → ℝ) (q : ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hp : ∀ i, p i ≤ 1) (hq : 0 ≤ q) :
    (∑ i, (p i-q)*f i) ≤
      ((univ.filter fun i => q < p i).card : ℝ) := by
  calc
    _ ≤ ∑ i, if q < p i then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      split_ifs with h
      · nlinarith [(hf i).1, (hf i).2, hp i]
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) (hf i).1
    _ = _ := by rw [← sum_filter]; simp

/-- Conservative arithmetic for one step of the density increase. -/
theorem gain (s p q a b : ℝ) (h : s ≤ q-p+a+b)
    (ha : a ≤ s/4) (hb : b ≤ s/4) : p+s/2 ≤ q := by linarith

/-- A bounded number of strict increases is enough. -/
theorem terminate (p c : ℝ) (L : ℕ) (h : 1 < p+(L:ℝ)*c)
    (x : ℕ → ℝ) (hx : x 0 = p) (hu : x L ≤ 1) :
    ∃ j < L, x (j+1) < x j + c := by
  by_contra! hstep
  have lower (i : ℕ) (hi : i ≤ L) : p+(i:ℝ)*c ≤ x i := by
    induction i with
    | zero => simp [hx]
    | succ i ih =>
      have d := hstep i (by omega)
      push_cast
      linarith [ih (by omega)]
  linarith [lower L le_rfl]

/-- Expand the residual term by summing the antisymmetric square projection. -/
theorem projected_square {ι : Type*} [Fintype ι] (p : ι → ℝ) (A : ι → ι → ℝ) :
    (∑ i, ∑ j, p i*p j*(A i j-A j i)^2) / 2 =
    (∑ i, ∑ j, p i*p j*(A i j)^2) - ∑ i, ∑ j, p i*p j*(A i j*A j i) := by
  have h : (∑ i, ∑ j, p i*p j*(A j i)^2) = ∑ i, ∑ j, p i*p j*(A i j)^2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  have row (i j : ι) : p i*p j*(A i j-A j i)^2 =
      p i*p j*(A i j)^2 + p i*p j*(A j i)^2 - 2*(p i*p j*(A i j*A j i)) := by ring
  simp only [row, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith

/-- The covariance for a linear combination of change rate and averaged degree. -/
theorem score (β p b V o a c δ u v : ℝ) (hb : 2*b = 1+β-δ) (hp : 2*p = 1+β) :
    u*((β+V+β^2+δ-2*(a+c-o))/2-p*δ)+v*((V+β^2+β)/2-p*β) =
    u*(β*b+V/2+o-a-c)+v*V/2 := by
  linear_combination -u*β/2*hb + (-u*δ-v*β)/2*hp

def cmp (x y : ℝ) : ℝ := if x < y then -1 else if y < x then 1 else 0

theorem rank_triple (x y z : ℝ) :
    cmp x y * cmp x z + cmp y z * cmp y x + cmp z x * cmp z y ≤ 1 := by
  unfold cmp
  split_ifs <;> norm_num <;> linarith

/-- Averaging the three possible roots gives a sharp bound for the squared rank. -/
theorem rank_energy {ι : Type*} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    3 * (∑ i, p i * (∑ j, p j * cmp (f i) (f j))^2) ≤ 1 := by
  let g (i j k : ι) := p i * p j * p k * (cmp (f i) (f j) * cmp (f i) (f k))
  have rot : (∑ i, ∑ j, ∑ k, g j k i) = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_comm)
  have rot' : (∑ i, ∑ j, ∑ k, g k i j) = ∑ i, ∑ j, ∑ k, g i j k := by
    calc
      _ = ∑ i, ∑ k, ∑ j, g k i j := sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := by rw [sum_comm]
  have expand : (∑ i, ∑ j, ∑ k, g i j k) =
      ∑ i, p i * (∑ j, p j * cmp (f i) (f j))^2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sq, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold g
    ring
  have b : (∑ i, ∑ j, ∑ k, (g i j k+g j k i+g k i j)) ≤
      ∑ i, ∑ j, ∑ k, p i*p j*p k := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (rank_triple (f i) (f j) (f k))
      (mul_nonneg (mul_nonneg (hp i) (hp j)) (hp k))
    unfold g
    linarith
  simp only [sum_add_distrib, rot, rot', expand, ← mul_sum, hs, mul_one] at b
  linarith

theorem rank_closure (v a t d : ℝ) (h : v ≤ a*t+d/2) (hr : 3*t^2 ≤ v) :
    v ≤ a^2/3+d := by
  nlinarith [sq_nonneg (a-3*t)]

end
end E86AxisGain

#print axioms E86AxisGain.top_budget
#print axioms E86AxisGain.gain
#print axioms E86AxisGain.terminate
#print axioms E86AxisGain.projected_square
#print axioms E86AxisGain.score
#print axioms E86AxisGain.rank_triple
#print axioms E86AxisGain.rank_energy
#print axioms E86AxisGain.rank_closure
