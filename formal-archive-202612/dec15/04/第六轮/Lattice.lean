import Mathlib

namespace Smith04
open Finset Matrix
set_option maxHeartbeats 500000

/-- The valuation of the integral quotient in 26*C = p^(2*m).
    The equality is used without inverting 26 in the residue field. -/
theorem quotient_level {R : Type*} [CommRing R] [IsDomain R]
    (p u v : R) (e r m : ℕ) (hp : p ≠ 0) (hnu : ¬IsUnit p)
    (hu : IsUnit u) (hv : IsUnit v)
    (he : (26:R) = u*p^e) (hh : 26*(v*p^r) = p^(2*m)) :
    e + r = 2*m := by
  have h : u*v*p^(e+r) = p^(2*m) := by
    rw [he] at hh
    rw [pow_add]
    linear_combination hh
  apply le_antisymm
  · rw [← pow_dvd_pow_iff hp hnu, ← h]
    exact dvd_mul_left _ _
  · rw [← pow_dvd_pow_iff hp hnu, ← (hu.mul hv).dvd_mul_left, h]

/-- Pair two individually saturated lattice vectors. -/
theorem saturation {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
    (A B : Matrix I J R) (D : Matrix J J R)
    (C p : R) (a b : ℕ) (x y : J → R) (z w : I → R)
    (h : Aᵀ * B = C • D)
    (hx : A *ᵥ x = (p^a) • z) (hy : B *ᵥ y = (p^b) • w) :
    p^(a+b) * (z ⬝ᵥ w) = C * (x ⬝ᵥ (D *ᵥ y)) := by
  calc
    _ = (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
      rw [hx,hy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,pow_add,mul_assoc]
    _ = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
      rw [← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]
    _ = _ := by rw [h,smul_mulVec,dotProduct_smul,smul_eq_mul]

/-- A unit entry in the pairing of two saturated columns detects
    the lower bound on the sum of their depths. -/
theorem lower_sum {R : Type*} [CommRing R] [IsDomain R] (p a b : R)
    (s t r : ℕ) (hp : p ≠ 0) (hu : ¬IsUnit p) (ha : IsUnit a)
    (h : p^(s+t)*a = p^r*b) : r ≤ s+t := by
  rw [← pow_dvd_pow_iff hp hu, ← ha.dvd_mul_right,h]
  exact dvd_mul_right _ _

/-- Orthogonality to the fixed column of the other factor
    controls every coordinate in the saturated column space. -/
theorem anchor {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (y v : I → R) (j : I) (p : R) (b : ℕ)
    (hu : IsUnit (y j)) (hs : ∀ i, i ≠ j → p^b ∣ y i)
    (ho : ∑ i, v i * (y i)^2 = 0) : p^(2*b) ∣ v j := by
  have hg : p^(2*b) ∣ ∑ i ∈ univ.erase j, v i * (y i)^2 := by
    apply dvd_sum
    intro i hi
    rw [mul_comm 2 b,pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hs i (mem_erase.mp hi).1) 2) _
  rw [← add_sum_erase univ (fun i => v i * (y i)^2) (mem_univ j)] at ho
  rw [← (hu.pow 2).dvd_mul_right, eq_neg_of_add_eq_zero_left ho, dvd_neg]
  exact hg

#print axioms quotient_level
#print axioms saturation
#print axioms lower_sum
#print axioms anchor
end Smith04
