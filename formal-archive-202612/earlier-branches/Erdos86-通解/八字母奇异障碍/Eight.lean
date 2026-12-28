import Mathlib.Tactic

/-! Elementary inputs for the eight-symbol obstruction and the two-colour reduction. -/
namespace E86Eight
noncomputable section
open Finset

theorem averageSquare {I : Type*} [Fintype I] (m x : I → ℝ) (hp : ∀ i, 0 ≤ m i)
    (hm : ∑ i, m i = 1) : (∑ i, m i*x i)^2 ≤ ∑ i, m i*(x i)^2 := by
  let a := ∑ i, m i*x i
  have h : 0 ≤ ∑ i, m i*(x i-a)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have he : ∑ i, m i*(x i-a)^2 =
      (∑ i, m i*(x i)^2) - 2*a*(∑ i, m i*x i) + (∑ i, m i)*a^2 := by
    simp only [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he, hm] at h
  unfold a at h
  nlinarith

theorem collision {I J : Type*} [Fintype I] [Fintype J]
    (m : I → ℝ) (n : J → ℝ) (K : I → J → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ j, 0 ≤ n j)
    (hm' : ∑ i, m i = 1) (hn' : ∑ j, n j = 1) :
    (∑ j, n j*(∑ i, m i*K i j))^4 ≤
      ∑ i, m i*(∑ k, m k*(∑ j, n j*(K i j*K k j))^2) := by
  let h := fun i k => ∑ j, n j*(K i j*K k j)
  have e : ∑ j, n j*(∑ i, m i*K i j)^2 = ∑ i, m i*(∑ k, m k*h i k) := by
    simp only [h, sq, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  have a := averageSquare n (fun j => ∑ i, m i*K i j) hn hn'
  rw [e] at a
  have b := averageSquare m (fun i => ∑ k, m k*h i k) hm hm'
  have c := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left (averageSquare m (h i) hm hm') (hm i))
  apply le_trans _ (le_trans b c)
  rw [show (4:ℕ) = 2*2 by decide, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) a 2

theorem phase (a b : ℝ) (h : a=0 ∨ a=1) (k : a+b=1) : a*b=0 := by
  rcases h with rfl|rfl <;> simp_all

theorem spread (a b c d : ℝ) (hc : 0 < c)
    (hd : 0 < d) (eqn : a=b+c*d) : b<a := by
  linarith [mul_pos hc hd]

theorem cost (p e t : ℝ) (hp : 0 < p) (he : p < 1)
    (hi : 0 < t) (q : e = t*p*(1-p)) : 0 < e := by
  rw [q]
  exact mul_pos (mul_pos hi hp) (sub_pos.mpr he)

theorem signVariance (a b z : ℝ) :
    ((a+b)/2)^2+((a-b)/2)^2*z =
      ((1+z)*(a^2+b^2)+2*(1-z)*a*b)/4 := by ring

end
end E86Eight
#print axioms E86Eight.averageSquare
#print axioms E86Eight.collision
#print axioms E86Eight.phase
#print axioms E86Eight.spread
#print axioms E86Eight.cost
#print axioms E86Eight.signVariance
