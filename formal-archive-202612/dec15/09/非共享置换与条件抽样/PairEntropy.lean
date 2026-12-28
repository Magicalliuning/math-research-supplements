import Mathlib.Tactic
namespace Erdos564PairEntropy
open Finset

/-- If the total information deficit is small and deficits increase,
    some conditional mutual information in the first half is small. -/
theorem entropy_prefix (e : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (D : ℝ) (he : ∀ i, 0 ≤ e i) (hmono : Monotone e)
    (ht : ∑ i ∈ range (m+m), e i ≤ D) :
    ∃ j < m, e j ≤ D / m ∧ e (j+1) - e j ≤ D / (m:ℝ)^2 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have upper : e m ≤ D / m := by
    rw [le_div_iff₀ hp, mul_comm]
    rw [sum_range_add] at ht
    have h := sum_le_sum (s := range m) (f := fun _ => e m)
      (g := fun i => e (m+i)) (fun i _ => hmono (Nat.le_add_right _ i))
    rw [sum_const, card_range, nsmul_eq_mul] at h
    linarith only [h, ht, sum_nonneg (s := range m) (f := e) (fun i _ => he i)]
  by_contra! hn
  have hh : ∑ _ ∈ range m, D / (m:ℝ)^2 <
      ∑ i ∈ range m, (e (i+1) - e i) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i hi
    have hi' := mem_range.mp hi
    exact hn i hi' ((hmono hi'.le).trans upper)
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul] at hh
  have eq : (m:ℝ) * (D / (m:ℝ)^2) = D/m := by field_simp
  linarith only [eq, hh, he 0, upper]

/-- At most three factor lists of size d for one repeated column, and
    a quadratic allowance for disagreements when selecting pairs. -/
theorem extension_margin (C L d : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L) (hd : 0 ≤ d) :
    let q := 100*(C + L + d^3 + 20)
    1 + (L+4+C-q)/3 - 1/2 + d^3/2 ≤ -q/8 ∧
    1 + (L+4+C-12*q)/3 - 1/2 + q ≤ -q/8 ∧
    2 + (L+4+C-2*q)/3 - 1/2 + q/2 ≤ -q/8 := by
  have hp : 0 ≤ d^3 := by positivity
  dsimp
  constructor
  · linarith
  constructor <;> linarith

/-- Pointwise domination transfers the bad-pair probability. -/
theorem transfer_pairs {α : Type*} (B : Finset (α × α)) (μ u : α → ℝ)
    (K : ℝ) (hk : 0 ≤ K) (hp : ∀ x, 0 ≤ u x) (hm : ∀ x, 0 ≤ μ x)
    (hle : ∀ x, u x ≤ K * μ x) :
    ∑ p ∈ B, u p.1 * u p.2 ≤ K^2 * ∑ p ∈ B, μ p.1 * μ p.2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [show K^2 * (μ p.1 * μ p.2) = (K * μ p.1) * (K * μ p.2) by ring]
  exact mul_le_mul (hle _) (hle _) (hp _) (mul_nonneg hk (hm _))

/-- The mass lost by discarding a very dense part and a very light part. -/
theorem trimmed_support (D heavy light kept N L size : ℝ) (hD : 0 ≤ D)
    (hL : 0 < L) (hN : 0 < N)
    (kl : heavy * (16*(D+2)) - 1 ≤ 4*(D+1))
    (hl : light ≤ 1/4) (hs : heavy + light + kept = 1)
    (hk : kept ≤ size * (L/N)) : N/(2*L) ≤ size := by
  have hh : heavy ≤ 1/4 := by
    by_contra! h
    nlinarith only [kl, mul_pos (sub_pos.mpr h) (by linarith : 0 < D+2)]
  rw [div_le_iff₀ (by positivity : 0 < 2*L)]
  rw [← mul_div_assoc, le_div_iff₀ hN] at hk
  nlinarith only [hk, mul_le_mul_of_nonneg_right
    (show (1/2:ℝ) ≤ kept by linarith) hN.le]

#print axioms entropy_prefix
#print axioms extension_margin
#print axioms transfer_pairs
#print axioms trimmed_support
end Erdos564PairEntropy
