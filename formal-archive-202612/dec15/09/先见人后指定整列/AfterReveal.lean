import Mathlib.Tactic
namespace Erdos564AfterReveal
open Finset
variable {I A : Type*} [Fintype I] [Fintype A]

/-- A dependence rules out the indicated strict/weak sign pattern. -/
theorem noSigns (a z : I → ℝ) (h : ∑ i, a i * z i = 0)
    (p : ∃ i, 0 < a i) (s : ∀ i, 0 < a i ↔ 0 < z i) : False := by
  obtain ⟨i, hi⟩ := p
  have hp : 0 < ∑ j, a j * z j := by
    apply sum_pos'
    · intro j _
      by_cases ha : 0 < a j
      · exact (mul_pos ha ((s j).mp ha)).le
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt ha)
          (le_of_not_gt fun e => ha ((s j).mpr e))
    · exact ⟨i, mem_univ i, mul_pos hi ((s i).mp hi)⟩
  linarith

omit [Fintype A] in
theorem transfer (g f : A → ℝ) (a : A)
    (same : ∀ b c, 0 < g b - g c ↔ 0 < f b - f c)
    (mn : ∀ b, g a ≤ g b) : ∀ b, f a ≤ f b := by
  intro b
  exact sub_nonpos.mp (le_of_not_gt fun h =>
    (not_lt_of_ge (sub_nonpos.mpr (mn b))) ((same a b).mpr h))

theorem centered (g : A → ℝ) (a : A) (h : ∀ b, g a ≤ g b) :
    (Fintype.card A : ℝ) * g a - ∑ b, g b ≤ 0 := by
  have hh : ∑ _b : A, g a ≤ ∑ b, g b := sum_le_sum fun i _ => h i
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  exact sub_nonpos.mpr hh

/-- The two equal-size samples have internal density at most 3v/2 and
    crossing density at most v/2. Ordered pair counts are used. -/
theorem twoParts {v s x y z : ℝ} (hv : 0 ≤ v) (hs : 1 ≤ s)
    (hx : x ≤ (3*v/2)*s*(s-1)) (hy : y ≤ (3*v/2)*s*(s-1))
    (hz : z ≤ (v/2)*s*s) : x+y+2*z ≤ v*(2*s)*(2*s-1) := by
  have sn : 0 ≤ s := by linarith
  linarith [mul_nonneg hv sn]

theorem densityGap {k n : ℝ} (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    0 < n*(n-(k-1))*2*k - n*(n-1)*(k-1) := by
  have hp : 0 < n := by linarith
  have hq : 0 < k*(n-2*k)+k+n+1 := by
    have e : 0 ≤ k*(n-2*k) := mul_nonneg (by linarith) (by linarith)
    linarith
  nlinarith [mul_pos hp hq]

theorem nextBranch {n mass p : ℝ} (hn : 0 < n) (hm : 0 < mass)
    (h : n*p = mass) : 0 < p := by
  by_contra! he
  linarith [mul_nonpos_of_nonneg_of_nonpos hn.le he]

theorem capacity (w : I → ℝ) {D : ℝ} (hc : ∀ i, D * w i ≤ 1)
    (s : ∑ i, w i = 1) : D ≤ (Fintype.card I : ℝ) := by
  have a : D * ∑ i, w i ≤ ∑ _i : I, (1 : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hc i
  simpa [s] using a

theorem coarsen (p q : I → ℝ) {D : ℝ} (h : ∀ i, D * p i ≤ q i) :
    D * ∑ i, p i ≤ ∑ i, q i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => h i

#print axioms noSigns
#print axioms transfer
#print axioms centered
#print axioms twoParts
#print axioms densityGap
#print axioms nextBranch
#print axioms capacity
#print axioms coarsen
end Erdos564AfterReveal
