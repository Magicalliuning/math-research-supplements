import Mathlib

/-! Finite estimates for the difference and digit-block tests for Erdős 66. -/

namespace Erdos66Differences

open Finset

/-- Removing the phase transfers squared Fourier error to the autocorrelation. -/
theorem modulus_energy {ι : Type*} (S : Finset ι) (F G : ι → ℂ) :
    (∑ i ∈ S, (‖F i‖ ^ 2 - ‖G i‖) ^ 2) ≤
      ∑ i ∈ S, ‖F i ^ 2 - G i‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  have h := abs_norm_sub_norm_le (F i ^ 2) (G i)
  rw [Complex.norm_pow] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Total mass on a prescribed set of lags costs at most its cardinality times
the squared error after subtracting the reference mass. -/
theorem lag_sum_sq {ι : Type*} (D : Finset ι) (a b : ι → ℝ) :
    ((∑ i ∈ D, a i) - ∑ i ∈ D, b i) ^ 2 ≤
      (D.card : ℝ) * ∑ i ∈ D, (a i - b i) ^ 2 := by
  simpa [Finset.sum_sub_distrib] using
    Finset.sum_mul_sq_le_sq_mul_sq D (fun _ ↦ (1 : ℝ)) (fun i ↦ a i - b i)

/-- When the middle block agrees, it cancels in the ordinary integer difference. -/
theorem middle_cancels (x y P H : ℕ) (same : x / P % H = y / P % H) :
    (x : ℤ) - y = ((x % P : ℕ) : ℤ) - (y % P : ℕ) +
      (P : ℤ) * H * (((x / P / H : ℕ) : ℤ) - (y / P / H : ℕ)) := by
  have decomp (n : ℕ) :
      (n : ℤ) = (n % P : ℕ) + (P : ℤ) *
        ((n / P % H : ℕ) + (H : ℤ) * (n / P / H : ℕ)) := by
    exact_mod_cast (show n = n % P + P * (n / P % H + H * (n / P / H)) by
      rw [Nat.mod_add_div, Nat.mod_add_div])
  have hx := decomp x
  rw [same] at hx
  linear_combination hx - decomp y

/-- In a canonical difference the shared block leaves only the two possible
borrow values. The low remainder still lies in the ordinary unsigned range. -/
theorem middle_borrow (x y P H : ℕ) (hP : 0 < P)
    (same : x / P % H = y / P % H) :
    ∃ low borrow : ℤ, 0 ≤ low ∧ low < P ∧ (borrow = 0 ∨ borrow = -1) ∧
      (x : ℤ) - y = low + P * (borrow +
        H * (((x / P / H : ℕ) : ℤ) - (y / P / H : ℕ))) := by
  let a : ℤ := ((x % P : ℕ) : ℤ) - (y % P : ℕ)
  have range {u v : ℕ} (hu : u < P) (hv : v < P) :
      -(P : ℤ) < (u : ℤ) - v ∧ (u : ℤ) - v < P := by omega
  have ha : -(P : ℤ) < a ∧ a < P := range (Nat.mod_lt x hP) (Nat.mod_lt y hP)
  by_cases hs : 0 ≤ a
  · refine ⟨a, 0, hs, ha.2, Or.inl rfl, ?_⟩
    rw [middle_cancels x y P H same]
    dsimp [a]
    ring
  · refine ⟨a + P, -1, by omega, by omega, Or.inr rfl, ?_⟩
    rw [middle_cancels x y P H same]
    dsimp [a]
    ring

/-- Both lower and upper digit differences vary over short signed intervals. -/
theorem middle_support (P H T : ℕ) (hP : 0 < P) (hH : 0 < H)
    (hT : 0 < T) :
    ∃ D : Finset ℤ, D.card ≤ (2 * P - 1) * (2 * T - 1) ∧
      ∀ x < P * H * T, ∀ y < P * H * T,
        x / P % H = y / P % H → (x : ℤ) - y ∈ D := by
  let lo := Finset.Icc (1 - (P : ℤ)) ((P : ℤ) - 1)
  let hi := Finset.Icc (1 - (T : ℤ)) ((T : ℤ) - 1)
  let pack (v : ℤ × ℤ) := v.1 + (P : ℤ) * H * v.2
  refine ⟨(lo ×ˢ hi).image pack, ?_, ?_⟩
  · calc
      _ ≤ (lo ×ˢ hi).card := Finset.card_image_le
      _ = lo.card * hi.card := Finset.card_product _ _
      _ = _ := by
        have hc (n : ℕ) (hn : 0 < n) :
            (Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1)).card = 2 * n - 1 := by
          rw [Int.card_Icc]
          omega
        rw [show lo.card = _ from hc P hP, show hi.card = _ from hc T hT]
  · intro x hx y hy same
    have small (a : ℕ) (ha : a < P * H * T) : a / P / H < T := by
      apply (Nat.div_lt_iff_lt_mul hH).2
      apply (Nat.div_lt_iff_lt_mul hP).2
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using ha
    have signed {a b n : ℕ} (ha : a < n) (hb : b < n) :
        (a : ℤ) - b ∈ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1) := by
      rw [Finset.mem_Icc]
      omega
    apply Finset.mem_image.mpr
    refine ⟨(↑(x % P) - ↑(y % P), ↑(x / P / H) - ↑(y / P / H)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨signed (Nat.mod_lt x hP) (Nat.mod_lt y hP),
        signed (small x hx) (small y hy)⟩
    · exact (middle_cancels x y P H same).symm

end Erdos66Differences

#print axioms Erdos66Differences.modulus_energy
#print axioms Erdos66Differences.lag_sum_sq
#print axioms Erdos66Differences.middle_cancels
#print axioms Erdos66Differences.middle_borrow
#print axioms Erdos66Differences.middle_support
