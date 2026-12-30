import Mathlib

namespace WilsonWall
open MeasureTheory

/-- The actual antipodal two-wall cancellation, in integral form. -/
theorem antipodal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p φ : α → ℝ) (hp : ∀ x, p x ≠ 0) (hφ : ∫ x, (φ x)^2 ∂μ = 1)
    (c Z : ℝ) :
    (∫ x, (p x ^ 2 / Z) * (c * φ x / p x)^2 ∂μ) = c^2/Z := by
  have h (x : α) : (p x ^ 2 / Z) * (c * φ x / p x)^2 =
      (c^2 / Z) * φ x ^ 2 := by
    rw [div_pow, mul_pow]
    have hpx := hp x
    by_cases hZ : Z = 0
    · simp [hZ]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, hφ, mul_one]

/-- One physical unit of extra distance on the far side. -/
theorem antipodal_ratio (ρ Z : ℝ) (n : ℕ) :
    (ρ^(n+1+2) - ρ^(n+1))^2 / Z =
    ρ^2 * ((ρ^(n+2) - ρ^n)^2 / Z) := by
  simp only [pow_add, pow_one]
  ring

/-- Discrete information comparison. No entropy or norm assumptions
are smuggled into monotonicity: only the entropy slopes d need increase. -/
theorem information_bound (H r s : ℕ) (hs : 1 ≤ s) (hsr : s ≤ r) (hr : r < H)
    (d : ℕ → ℝ) (hd : MonotoneOn d (Set.Icc 1 (2*H-2))) :
    ((r-s+1 : ℕ) : ℝ) * (d (H-1) - d (H-s)) ≤
      ∑ j ∈ Finset.Icc 1 r, (d (H+j-1) - d (H-j)) := by
  have good (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ 2*H-2) :
      i ∈ Set.Icc 1 (2*H-2) := ⟨hi,hl⟩
  have diff (j : ℕ) (hj : j ∈ Finset.Icc s r) :
      d (H-1) - d (H-s) ≤ d (H+j-1) - d (H-j) := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    apply sub_le_sub
    · exact hd (good _ (by omega) (by omega)) (good _ (by omega) (by omega)) (by omega)
    · exact hd (good _ (by omega) (by omega)) (good _ (by omega) (by omega)) (by omega)
  have h := Finset.sum_le_sum diff
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show r+1-s = r-s+1 by omega] at h
  refine h.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro j hj _
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    exact sub_nonneg.mpr (hd (good _ (by omega) (by omega))
      (good _ (by omega) (by omega)) (by omega))

/-- In the one-sided recurrence one pays an additive error; this
avoids dividing two variance losses, even if the near loss vanishes. -/
theorem additive_step {c u v w e δ : ℝ} (hc : c ≤ 1)
    (near : c*(v-e) ≤ v-u) (far : v-w ≤ δ) :
    u ≤ (1-c)*w + c*e + (1-c)*δ := by
  nlinarith only [near,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr far)]

/-- A geometric bound valid even when the short arc has length zero. -/
theorem geometric_factor (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    ((n : ℝ)+1)*y^n*(1-y) ≤ 1 := by
  have h : ((n : ℝ)+1)*y^n ≤ ∑ i ∈ Finset.range (n+1), y^i := by
    have hsum := Finset.sum_le_sum (s := Finset.range (n+1))
      (f := fun _ => y^n) (g := fun i => y^i) (fun i hi =>
        pow_le_pow_of_le_one hy hy1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    simpa using hsum
  refine (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy1)).trans ?_
  have e := geom_sum_mul y (n+1)
  linarith [pow_nonneg hy (n+1)]

/-- Uniform bound on the whole backward contribution per mode, relative
to the reversed endpoint. It is cubic because the source has a time difference. -/
theorem cubic_leak (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (R n : ℕ) (hn : 3*n ≤ R) :
    y^R*(1-y)^3 ≤ 1/((n : ℝ)+1)^3 := by
  have h := geometric_factor y hy hy1 n
  have hsub := sub_nonneg.mpr hy1
  have hc := pow_le_pow_left₀ (by positivity) h 3
  have hp := pow_le_pow_of_le_one hy hy1 hn
  refine (mul_le_mul_of_nonneg_right hp (pow_nonneg hsub 3)).trans ?_
  rw [le_div_iff₀ (by positivity), Nat.mul_comm 3 n, pow_mul]
  convert hc using 1 <;> ring

/-- A complete mode of u-w, including both time arcs. No division
by the smaller eigenvalue and no positivity assumption on the gap. -/
theorem mode_bound (a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) (k R : ℕ) :
    a^(k+1)*z^R*(z-a)^2 - a^k*z^(R+1)*(z-a)^2 ≤
      a^(k+R+3) / (((R/3 : ℕ) : ℝ)+1)^3 := by
  have eq : a^(k+1)*z^R*(z-a)^2 - a^k*z^(R+1)*(z-a)^2 =
      a^k*z^R*(a-z)^3 := by
    rw [pow_succ, pow_succ z]
    ring
  rw [eq]
  rcases le_or_gt a z with he | he
  · have hneg : (a-z)^3 ≤ 0 := by
      rw [show (3 : ℕ) = 2+1 by rfl, pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr he)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by positivity)
  · have hpos := hz.trans_lt he
    have hh := cubic_leak (z/a) (by positivity) ((div_le_one hpos).mpr he.le)
      R (R/3) (Nat.mul_div_le R 3)
    have fac : a^k*z^R*(a-z)^3 = a^(k+R+3)*((z/a)^R*(1-z/a)^3) := by
      rw [pow_add, pow_add, div_pow]
      field_simp
    rw [fac]
    simpa only [← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left hh (pow_nonneg ha (k+R+3))

end WilsonWall

#print axioms WilsonWall.antipodal
#print axioms WilsonWall.antipodal_ratio
#print axioms WilsonWall.information_bound
#print axioms WilsonWall.additive_step
#print axioms WilsonWall.geometric_factor
#print axioms WilsonWall.cubic_leak
#print axioms WilsonWall.mode_bound
