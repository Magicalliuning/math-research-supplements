import Mathlib
/- Local lemmas. The orientation count, Walsh table, lifting hypotheses, SDP duality
   and the branch-to-score conversion are justified outside this Lean file. -/
namespace PriceTransfer
open Matrix

/-- Correct the common off-diagonal Gram block. Work on the support of the
anchor Gram, so that J is an ordinary symmetric inverse. -/
theorem gram_repair {R S T U : Type*} [Fintype R] [Fintype S] [Fintype T]
    [DecidableEq S]
    (A : Matrix R S ℝ) (X : Matrix T S ℝ) (D : Matrix T U ℝ)
    (J : Matrix S S ℝ) (hj : Jᵀ = J) (hinv : (Aᵀ * A) * J = 1) :
    let B := -(A * J * Xᵀ * D)
    Aᵀ * B + Xᵀ * D = 0 ∧ Bᵀ * B = Dᵀ * X * J * Xᵀ * D := by
  have e : Aᵀ * (A * J * Xᵀ * D) = Xᵀ * D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  constructor
  · simp only [Matrix.mul_neg, e, neg_add_cancel]
  · dsimp
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hj]
    simp only [Matrix.mul_assoc] at e ⊢
    rw [e]

/-- The noncommutative price comparison becomes scalar on an arbitrary test vector.
The zero Walsh mode on the selected output has mass a; elsewhere it has mass b. -/
theorem common_floor (price s x a b u v w r₀ r₁ r₂ r₃ r₄ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : x = a + u + b + v + w)
    (hp : 3*(r₀*a+r₁*u+r₂*b+r₃*v+r₄*w) ≤ 1199 * price + s*x)
    (h₀ : 1199*(9774/10000:ℝ) ≤ 3*r₀ - s)
    (h₁ : 1199*(784/10000:ℝ) ≤ 3*r₁ - s)
    (h₂ : 1199*(864/10000:ℝ) ≤ 3*r₂ - s)
    (h₃ : 1199*(784/10000:ℝ) ≤ 3*r₃ - s)
    (h₄ : 1199*(784/10000:ℝ) ≤ 3*r₄ - s) :
    (49/625:ℝ)*x + (899/1000:ℝ)*a + (1/125:ℝ)*b ≤ price := by
  subst x
  linarith only [hp, mul_le_mul_of_nonneg_right h₀ ha, mul_le_mul_of_nonneg_right h₁ hu,
    mul_le_mul_of_nonneg_right h₂ hb, mul_le_mul_of_nonneg_right h₃ hv,
    mul_le_mul_of_nonneg_right h₄ hw]

theorem strict_price_gap : (39/500:ℝ) < 49/625 := by norm_num

/-- Given an estimate on repair cost and on new mass, extract the gain. -/
theorem repaired_gain (g C n z : ℝ)
    (hg : 0 < g) (hc : 0 < C) (hn : 0 < n)
    (hm : n*g ≤ C) (hz : g/2 ≤ z) :
    g^2/(64*C) ≤ z/(32*n) := by
  apply (div_le_div_iff₀ (by positivity : (0:ℝ) < 64*C) (by positivity : (0:ℝ) < 32*n)).2
  nlinarith only [mul_le_mul_of_nonneg_right hm hg.le,
    mul_le_mul_of_nonneg_right hz hc.le]

#print axioms gram_repair
#print axioms common_floor
#print axioms strict_price_gap
#print axioms repaired_gain
end PriceTransfer

namespace PriceTransfer
/-- From the summed endpoint floor obtain the two nonnegative defects in (11).
    The finite matrix inequalities and their application to the label spaces
    are checked separately. -/
theorem endpoint_penalty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y r : E) (gap : ℝ)
    (h : (‖x - r‖ ^ 2 + ‖y - r‖ ^ 2) / 1024 ≤ gap) :
    ‖x - y‖ ^ 2 / 2048 + ‖(1/2 : ℝ) • (x + y) - r‖ ^ 2 / 512 ≤ gap := by
  have a : x - y = (x - r) - (y - r) := by abel
  have b : (1/2 : ℝ) • (x + y) - r = (1/2 : ℝ) • ((x - r) + (y - r)) := by module
  rw [a, b, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      norm_sub_sq_real, mul_pow, norm_add_sq_real]
  linarith only [h]
#print axioms endpoint_penalty
end PriceTransfer
