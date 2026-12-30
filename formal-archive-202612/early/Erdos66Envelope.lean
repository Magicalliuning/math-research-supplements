import Mathlib

/-! A fourth-moment bound on the discrepancy of every rectangle in a real array. -/

namespace Erdos66Envelope

open Finset

private theorem sum_sq_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

/-- Squaring row sums gives the sum of the column correlations. -/
theorem row_square {ι κ : Type*} (u : Finset ι) (t : Finset κ) (h : ι → κ → ℝ) :
    (∑ i ∈ u, (∑ j ∈ t, h i j)^2) = ∑ j ∈ t, ∑ k ∈ t, ∑ i ∈ u, h i j * h i k := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The same fourth moment bounds the cut on every pair of subsets. -/
theorem cut_fourth {ι κ : Type*} [DecidableEq κ] (u s : Finset ι) (v t : Finset κ)
    (hs : s ⊆ u) (ht : t ⊆ v) (h : ι → κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, h i j)^4 ≤ ((s.card : ℝ) * t.card)^2 *
      ∑ j ∈ v, ∑ k ∈ v, (∑ i ∈ u, h i j * h i k)^2 := by
  let inner := fun (j k : κ) ↦ ∑ i ∈ u, h i j * h i k
  let rows := fun i ↦ ∑ j ∈ t, h i j
  have h₁ := sum_sq_bound s rows
  have h₂ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ sq_nonneg (rows i))
  have ha := h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg s.card))
  have hb := mul_self_le_mul_self (sq_nonneg _) ha
  have h₃ := sum_sq_bound (t ×ˢ t) (fun p ↦ inner p.1 p.2)
  simp only [Finset.sum_product, Finset.card_product, Nat.cast_mul] at h₃
  have h₄ : (∑ j ∈ t, ∑ k ∈ t, (inner j k)^2) ≤ ∑ j ∈ v, ∑ k ∈ v, (inner j k)^2 := by
    apply le_trans (Finset.sum_le_sum (fun j (_ : j ∈ t) ↦
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun k _ _ ↦ sq_nonneg (inner j k))))
    exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun j _ _ ↦
      Finset.sum_nonneg (fun k _ ↦ sq_nonneg (inner j k)))
  have hc := h₃.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  calc
    _ = ((∑ i ∈ s, rows i)^2) * ((∑ i ∈ s, rows i)^2) := by dsimp [rows]; ring
    _ ≤ _ := hb
    _ = (s.card : ℝ)^2 * (∑ i ∈ u, (rows i)^2)^2 := by ring
    _ = (s.card : ℝ)^2 * (∑ j ∈ t, ∑ k ∈ t, inner j k)^2 := by rw [show (∑ i ∈ u, (rows i)^2) = _ from row_square u t h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by dsimp [inner]; ring

/-- Excess in the normalized fourth moment of a single Bernoulli edge. -/
theorem edge_fourth {z q : ℝ} (hz : 1 ≤ z) (hq : 0 ≤ q) :
    (1 + (z^4 - 1)*q) / (1 + (z-1)*q)^4 ≤ Real.exp ((z^4 - 1 - 4*(z-1))*q) := by
  let u := z - 1
  have hu : 0 ≤ u := sub_nonneg.mpr hz
  have hD : 0 ≤ z^4 - 1 - 4*(z-1) := by
    rw [show z^4 - 1 - 4*(z-1) = u^4 + 4*u^3 + 6*u^2 by dsimp [u]; ring]
    positivity
  have hx : 0 ≤ (z-1)*q := mul_nonneg hu hq
  have hbase : 0 < 1 + (z-1)*q := by linarith
  have hpow (x : ℝ) (hx' : 0 ≤ x) : 1 + 4*x ≤ (1+x)^4 := by
    rw [show (1+x)^4 = (1+4*x) + (6*x^2 + 4*x^3 + x^4) by ring]
    exact le_add_of_nonneg_right (by positivity)
  apply le_trans _ (Real.add_one_le_exp _)
  apply (div_le_iff₀ (pow_pos hbase _)).2
  have hm := mul_le_mul_of_nonneg_left (hpow _ hx) (show 0 ≤ (z^4-1-4*(z-1))*q+1 by positivity)
  have cross : 0 ≤ ((z^4-1-4*(z-1))*q) * (4*((z-1)*q)) := by positivity
  linarith [show ((z^4-1-4*(z-1))*q+1) * (1+4*((z-1)*q)) =
    1+(z^4-1)*q + ((z^4-1-4*(z-1))*q)*(4*((z-1)*q)) by ring]

/-- Independent edges in a matching have multiplicative generating functions. -/
theorem matching_fourth {ι : Type*} (s : Finset ι) (q : ι → ℝ) {z : ℝ}
    (hz : 1 ≤ z) (hq : ∀ i ∈ s, 0 ≤ q i) :
    (∏ i ∈ s, ((1+(z^4-1)*q i)/(1+(z-1)*q i)^4)) ≤
      Real.exp ((z^4-1-4*(z-1)) * ∑ i ∈ s, q i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod _ (fun i hi ↦ edge_fourth hz (hq i hi))
  intro i hi
  have hz₄ : 1 ≤ z^4 := one_le_pow₀ hz
  have hq' := hq i hi
  have hn : 0 ≤ (z^4-1)*q i := mul_nonneg (sub_nonneg.mpr hz₄) hq'
  positivity

/-- Cancellation of the leading pinned moments for any nonempty family of rows. -/
theorem centered_moment {ι Ω : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (samples : Finset Ω) (mass : Ω → ℝ) (rows : Ω → ι → ℝ) (z δ : ℝ)
    (hz : 0 ≤ z) (hm : ∀ t ⊆ s,
      |(∑ ω ∈ samples, mass ω * ∏ i ∈ t, rows ω i) - z^t.card| ≤ δ) :
    |∑ ω ∈ samples, mass ω * ∏ i ∈ s, (rows ω i - z)| ≤ (1+z)^s.card * δ := by
  let coeff := fun t : Finset ι ↦ (-z)^(s \ t).card
  let moment := fun t : Finset ι ↦ ∑ ω ∈ samples, mass ω * ∏ i ∈ t, rows ω i
  have expand (f : ι → ℝ) : (∏ i ∈ s, (f i - z)) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, f i) * coeff t := by
    simpa [sub_eq_add_neg, coeff] using Finset.prod_add f (fun _ ↦ -z) s
  have vanish : (∑ t ∈ s.powerset, z^t.card * coeff t) = 0 := by
    simpa [hs.ne_empty] using (expand (fun _ ↦ z)).symm
  have weighted : (∑ ω ∈ samples, mass ω * ∏ i ∈ s, (rows ω i - z)) =
      ∑ t ∈ s.powerset, (moment t - z^t.card) * coeff t := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, vanish, sub_zero, expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp [moment, Finset.sum_mul, mul_assoc]
  have total : (∑ t ∈ s.powerset, z^(s \ t).card) = (1+z)^s.card := by
    simpa using (Finset.prod_add (fun _ : ι ↦ (1:ℝ)) (fun _ ↦ z) s).symm
  rw [weighted, ← total, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro t ht
  rw [abs_mul, show |coeff t| = z^(s \ t).card by simp [coeff, abs_of_nonneg hz]]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right (hm t (Finset.mem_powerset.mp ht))
    (pow_nonneg hz (s \ t).card)

/-- A shell with a positive multiplicative gain forces missing mass or discrepancy. -/
theorem shell_gain (z lo hi omitted error mass weight : ℝ) (hz : 0 ≤ z)
    (hlo : lo - omitted ≤ mass) (hcut : z * mass ≤ weight + error) (hhi : weight ≤ hi) :
    z * lo - hi ≤ z * omitted + error := by
  linarith [mul_le_mul_of_nonneg_left hlo hz]

end Erdos66Envelope

#print axioms Erdos66Envelope.row_square
#print axioms Erdos66Envelope.cut_fourth
#print axioms Erdos66Envelope.shell_gain

#print axioms Erdos66Envelope.edge_fourth
#print axioms Erdos66Envelope.matching_fourth

#print axioms Erdos66Envelope.centered_moment
