import Mathlib

namespace YangMillsFejerPacket
open Finset
noncomputable section

/-- Covariance of a normalized rectangular Fourier packet before dividing
by the number of sites. A row-summable comparison and entrywise error
suffice, with arbitrary modulating phases already absorbed into a. -/
theorem packet_cost {I : Type*} (s : Finset I) (a f : I → I → ℝ)
    (C δ : ℝ) (compare : ∀ i∈s, ∀ j∈s, a i j ≤ f i j + δ)
    (row : ∀ i∈s, ∑ j∈s, f i j ≤ C) :
    ∑ i∈s, ∑ j∈s, a i j ≤ s.card * (C + s.card * δ) := by
  calc
    _ ≤ ∑ i∈s, (C + s.card * δ) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ j∈s, (f i j+δ) := sum_le_sum (compare i hi)
        _ = ∑ j∈s, f i j + s.card*δ := by simp [Finset.sum_add_distrib]
        _ ≤ _ := by linarith [row i hi]
    _ = _ := by simp [mul_add]

/-- On a Fourier cell where phases have real parts at least c, the
squared norm of a rectangular exponential sum is at least (c bar n)^2. -/
theorem cell_floor {I : Type*} (s : Finset I) (z : I → ℂ) {c : ℝ}
    (hc : 0 ≤ c) (phase : ∀ j∈s, c ≤ (z j).re) :
    (s.card*c)^2 ≤ ‖∑ j∈s, z j‖^2 := by
  have h : s.card*c ≤ (∑ j∈s, z j).re := by
    rw [Complex.re_sum]
    calc
      _ = ∑ _j∈s, c := by simp
      _ ≤ _ := sum_le_sum phase
  have h' := h.trans (Complex.re_le_norm _)
  exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hc) h' _

/-- With normalized Fourier counting weights included in mass, a local
packet controls all spectral mass in the cell, including discrete atoms. -/
theorem cell_mass {I : Type*} [Fintype I] (cell : Finset I)
    (mass ker : I → ℝ) {floor cap : ℝ} (hm : ∀ i, 0 ≤ mass i)
    (hk : ∀ i, 0 ≤ ker i) (onCell : ∀ i∈cell, floor ≤ ker i)
    (expectation : ∑ i, ker i*mass i ≤ cap) :
    floor*(∑ i∈cell, mass i) ≤ cap := by
  rw [mul_sum]
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (onCell i hi) (hm i)).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (hk i) (hm i)).trans expectation)

/-- For decreasing structure factors, a backwards rectangle supplies
a pointwise envelope from a local unweighted mass estimate. -/
theorem backwards_count {I : Type*} (rect : Finset I) (S : I → ℝ)
    {value cap : ℝ} (down : ∀ i∈rect, value ≤ S i)
    (budget : ∑ i∈rect, S i ≤ cap) : rect.card * value ≤ cap := by
  calc
    _ = ∑ _i∈rect, value := by simp
    _ ≤ ∑ i∈rect, S i := sum_le_sum down
    _ ≤ cap := budget

/-- A single narrow coordinate cannot create a threshold-sized peak if
the largest possible one-axis enhancement is below that threshold. -/
theorem two_small_axes {C A B D x y z v : ℝ} (hc : 0 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ax : x ≤ A) (ay : y ≤ A) (az : z ≤ A)
    (small : C*A*B^2 < D) (peak : D ≤ v) (env : v ≤ C*x*y*z) :
    (B < x ∧ B < y) ∨ (B < x ∧ B < z) ∨ (B < y ∧ B < z) := by
  by_contra! h
  have hB : 0 ≤ B := by
    by_contra! hn
    exact (not_lt_of_ge (h.1 (lt_of_lt_of_le hn hx))) (lt_of_lt_of_le hn hy)
  have hxyz : x*y*z ≤ A*B^2 := by
    by_cases h1 : B < x
    · simpa [pow_two,mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul (h.1 h1) (h.2.1 h1) hz hB) (show 0 ≤ A from hx.trans ax) |>.trans'
          (mul_le_mul_of_nonneg_right ax (mul_nonneg hy hz))
    · by_cases h2 : B < y
      · have H := mul_le_mul_of_nonneg_left
            (mul_le_mul (le_of_not_gt h1) (h.2.2 h2) hz hB) (hy.trans ay)
        nlinarith only [H,mul_le_mul_of_nonneg_right ay (mul_nonneg hx hz)]
      · have H := mul_le_mul_of_nonneg_right
            (mul_le_mul (le_of_not_gt h1) (le_of_not_gt h2) hy hB) (hz.trans az)
        nlinarith only [H,mul_le_mul_of_nonneg_left az (mul_nonneg hx hy)]
  exact (not_lt_of_ge (peak.trans (env.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hxyz hc])))) small

end
end YangMillsFejerPacket
