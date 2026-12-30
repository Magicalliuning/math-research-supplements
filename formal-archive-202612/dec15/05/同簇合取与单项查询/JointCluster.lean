import Mathlib

/- Local checks.  The FK interpretation and graph construction are on paper. -/
namespace JointCluster

/- Exact evaluation of the three colour types in §2 of 2611.01368v1,
   using the graph in that paper, without expanding over edge subsets. -/
def lam : ℚ := 1/100
def q0 : ℚ := lam^4
def wx (r : ℕ) : ℚ := (1+lam)^r
def vy (r : ℕ) : ℚ := (1+lam^2)^r

def term (a b : Bool) (rs : List ℕ) : ℚ :=
  let m := q0 - rs.length
  let F := (rs.map wx).sum + m
  let G := (rs.map fun r => (wx r)^2).sum + m
  let Y := (rs.map vy).sum + m
  let A := fun (r : ℕ) =>
    (if a then G+(2*lam^2+lam^4)*(wx r)^2 else (F+lam^2*wx r)^2) *
    (F+lam*wx r) * (if b then vy r else Y)
  (rs.map A).sum + m*A 0

def Z (a b : Bool) : ℚ :=
  q0*(q0-1)*(q0-2)*term a b [1,1,1] +
    3*q0*(q0-1)*term a b [2,1] + q0*term a b [3]


set_option maxHeartbeats 1500000 in
theorem strict_gap : 1 / (10:ℚ)^50 <
    (q0 / (1-q0)) * (Z true true / Z false true - Z true false / Z false false) := by
  decide +kernel

/-- Power comparison by Bernoulli in blocks. -/
theorem power_blocks (x : ℝ) (n k : ℕ) (hx : 1 ≤ x) (hn : 1 ≤ (n:ℝ) * (x-1)) :
    2^k ≤ x^(n*k) := by
  have hle : 2 ≤ x ^ n := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ x-1 by linarith) n
    rw [show 1+(x-1)=x by ring] at h
    linarith
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) hle k

theorem power_gap (A B : ℝ) (ha : 1 ≤ A) (hba : (2:ℝ)^200 * A ≤ B)
    (d : ℝ) (hd : 1/10^50 < d) : A < d*(B-1) := by
  have h₀ : 0 ≤ B-1 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hd.le h₀
  linarith

/-- A,B are the two normalized partition powers. W is the wiring ratio. -/
theorem conditional_drop (A B W d e r : ℝ)
    (ha : 1 ≤ A) (hb : 1 < B) (hw : 1 ≤ W) (hr : 0 ≤ r)
    (hd : 0 < d) (he : e ≤ 1) (h : A < d*(B-1)) :
    e / (r+W*(B-1)) < d / (1+W*(A-1)) := by
  have hw0 : 0 < W := by linarith
  have hx : 0 < r+W*(B-1) := by nlinarith
  have hy : 0 < 1+W*(A-1) := by nlinarith
  apply (div_lt_div_iff₀ hx hy).2
  calc
    _ ≤ 1+W*(A-1) := by nlinarith
    _ ≤ W*A := by linarith
    _ < W*(d*(B-1)) := mul_lt_mul_of_pos_left h hw0
    _ ≤ d*(r+W*(B-1)) := by nlinarith

#print axioms strict_gap
#print axioms power_blocks
#print axioms power_gap
#print axioms conditional_drop
end JointCluster
