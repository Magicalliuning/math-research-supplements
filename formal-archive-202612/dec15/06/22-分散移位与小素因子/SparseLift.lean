import Mathlib

/-! Some local steps in the lifting and denominator arguments. -/
namespace A402459.SparseLift

theorem compat {ι : Type} (I : Finset ι) (L D n k e : ℤ)
    (z a u v : ι → ℤ) (hn : n = L * k + e)
    (ha : ∀ i ∈ I, a i = L * u i + v i)
    (hlin : D * n = ∑ i ∈ I, z i * a i)
    (hbound : |(∑ i ∈ I, z i * v i) - D * e| < L) :
    D * k = ∑ i ∈ I, z i * u i := by
  have h : L * (D * k - ∑ i ∈ I, z i * u i) = (∑ i ∈ I, z i * v i) - D * e := by
    rw [mul_sub, Finset.mul_sum]
    have hsum : (∑ i ∈ I, z i * a i) =
        (∑ i ∈ I, L * (z i * u i)) + ∑ i ∈ I, z i * v i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [ha i hi]
      ring
    rw [hn, hsum] at hlin
    linear_combination hlin
  rw [← h, abs_mul] at hbound
  have hL := lt_of_le_of_lt (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hbound
  rw [abs_of_pos hL] at hbound
  by_contra hne
  have hh := Int.one_le_abs (sub_ne_zero.mpr hne)
  nlinarith

theorem exponent (L m D s n w k e : ℤ)
    (hL : L = m * D + s) (hn : n = L * k + e) (hw : w = D * k) :
    n - m * w = e + s * k := by
  rw [hn, hL, hw]
  ring

theorem nonzeroPower {R : Type} [CommRing R] [IsReduced R] (x : R)
    (hx : x ≠ 0) (u : ℕ) : x ^ u ≠ 0 := by
  intro h
  exact hx (IsReduced.eq_zero x ⟨u, h⟩)

theorem factorDegree (u v a : ℕ) (hc : Nat.Coprime u v)
    (ha : 0 < a) (ha' : a ≤ u) (hd : u ∣ v * a) : a = u := by
  exact le_antisymm ha' (Nat.le_of_dvd ha (hc.dvd_of_dvd_mul_left hd))

theorem productExpansion (A B S T : ℤ) :
    (A * T - B * S) * (A * T + B * S) = A ^ 2 * T ^ 2 - B ^ 2 * S ^ 2 := by
  ring

theorem factorIdentity (x y A B S T s : ℤ) :
    A * T - s * B * S =
      S * T * x * (x - s * y) + (A - S * x ^ 2) * T - s * (B - T * x * y) * S := by
  ring

theorem commonBounds (L rInv G loss b₁ b₂ H logR : ℝ)
    (hl : L - 2 * loss - 2 * (b₁ + b₂) - 3 < G)
    (hu : G ≤ L - rInv + H + logR) :
    rInv < 2 * loss + 2 * (b₁ + b₂) + H + logR + 3 := by linarith

theorem contradiction (x y z : ℝ) (hx : x < 3 / 16) (hy : y < 1 / 2)
    (hz : z < 1 / 4) : x + y + z < 1 := by linarith

theorem halfBound (Ldiv G loss F T H logR : ℝ)
    (hF : F ≤ 3 + G + loss) (hT : T < 20 * F + 40)
    (hmin : Ldiv - H - logR - 2 ≤ T) :
    Ldiv < 20 * G + 20 * loss + H + logR + 102 := by linarith

#print axioms compat
#print axioms exponent
#print axioms nonzeroPower
#print axioms factorDegree
#print axioms productExpansion
#print axioms factorIdentity
#print axioms commonBounds
#print axioms contradiction
#print axioms halfBound
end A402459.SparseLift
