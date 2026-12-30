import Mathlib

/-! Algebraic checks for the two successive orders of vanishing.
    No formal subspace theorem or proof of H1. -/
namespace A402459.BalancedFiber

theorem firstBranch {K : Type*} [CommRing K] (d e B A R J : K)
    (h : R * J = 2 * e) :
    B * R^2 * J^2 - 16*A =
      4*(B*(e-d)^2 - 4*A) + 4*B*d*(2*e-d) := by
  linear_combination B * (R*J + 2*e) * h

theorem otherBranch {K : Type*} [CommRing K] (d e B A : K) :
    B*d^2 - 4*A = B*(e-d)^2 - 4*A + B*e*(2*d-e) := by ring

theorem sharedOrder (v a s t : ℤ) (h : s+t = a)
    (hs : min a v ≤ 2*s)
    (ht : min a v ≤ 2*t) :
    |2*s-a| ≤ a-min a v ∧ |2*t-a| ≤ a-min a v := by
  rw [abs_le, abs_le]
  omega

theorem twoStageOptimum (q g a b c : ℝ) :
    4*q*((a+b)*g+c*(q-g)-q*(a^2/2+b^2+c^2)) =
      3*g^2+(q-g)^2 - 2*(q*a-g)^2 - (2*q*b-g)^2 -
        (2*q*c-(q-g))^2 := by ring

theorem centeredCost (q g : ℝ) :
    3*g^2 + (q-g)^2 - 2*q*g = 4*(g-q/2)^2 := by ring

theorem allBalanced {ι : Type*} [Fintype ι] (q g : ι → ℝ)
    (hq : ∀ i, 0 < q i)
    (h : ∑ i, (3 * (g i)^2 + (q i-g i)^2) / (2*q i) ≤ ∑ i, g i) :
    ∀ i, g i = q i / 2 := by
  classical
  have hi (i : ι) : 0 ≤ (3*(g i)^2+(q i-g i)^2)/(2*q i) - g i := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (by linarith [hq i] : 0 < 2*q i)).mpr
    nlinarith only [sq_nonneg (g i - q i / 2)]
  have eq : ∑ i, ((3*(g i)^2+(q i-g i)^2)/(2*q i) - g i) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]
      exact sub_nonpos.mpr h
    · exact Finset.sum_nonneg fun i _ => hi i
  intro i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hi j)).mp eq i
    (Finset.mem_univ i)
  have hh := (div_eq_iff (by linarith [hq i] : 2*q i ≠ 0)).mp (sub_eq_zero.mp hz)
  nlinarith only [hh]

theorem halfBound (t : ℝ)
    (h : 2*(t-1/2)^2+((1-t)-1/2)^2 ≤ 1/4) :
    12*(t-1/2)^2 ≤ 1 := by linarith

#print axioms firstBranch
#print axioms otherBranch
#print axioms sharedOrder
#print axioms twoStageOptimum
#print axioms centeredCost
#print axioms allBalanced
#print axioms halfBound

end A402459.BalancedFiber
