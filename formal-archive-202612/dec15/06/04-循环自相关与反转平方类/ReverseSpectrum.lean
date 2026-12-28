import Mathlib

/-! Algebraic parts of the spectral obstruction and reversal construction.
    The number-field height theorem and A402459 are not formalized here. -/

namespace A402459.Spectrum

/-- If the first square is divisible to odd depth a, its order is strictly
    higher. A second square cannot then have order exactly a. -/
theorem parity_obstruction (a i j : ℕ) (ha : Odd a) (hi : a ≤ 2*i)
    (heq : a < 2*i → 2*j = a) : False := by
  obtain ⟨k,hk⟩ := ha
  omega

/-- Reversing the five occupied positions after stripping the zero suffix. -/
theorem evaluations (U : ℤ) :
    1 + (1+3)*(U+U^2) = (2*U+1)^2 ∧
    3*U^2 + (1+3)*(U+1) = 3*U^2 + 4*U+4 := by
  constructor <;> ring

/-- The two residue targets are 11 and 43. -/
theorem two_targets : (fun U : ℤ => 3*U^2+4*U+4) 1 = 11 ∧
    (fun U : ℤ => 3*U^2+4*U+4) 3 = 43 := by norm_num

/-- Clearing the inverse of z and u using conjugate variables. -/
theorem clear_inverse {R : Type*} [CommRing R] (z u v w : R)
    (hz : z*v = 1) (hu : u*w = 1)
    (hi : 1 + (1+v)*w*(1+w) = 0) :
    z*u^3 + (1+z)*u*(1+u) = 0 := by
  have h : z*(1+v) = z+1 := by rw [mul_add, mul_one, hz]
  have g : u*(1+w) = u+1 := by rw [mul_add, mul_one, hu]
  calc
    _ = z*u^3 + (z+1)*u*1*(u+1) := by ring
    _ = z*u^3 + (z*(1+v))*u*(u*w)*(u*(1+w)) := by rw [h,hu,g]
    _ = z*u^3 * (1 + (1+v)*w*(1+w)) := by ring
    _ = 0 := by rw [hi,mul_zero]

/-- No root when u = z^n with 5 dividing n and the inverse equation holds. -/
theorem reciprocal_obstruction (z u : ℂ) (n : ℕ) (hn : 5 ∣ n)
    (hu : u = z^n) (h : 1 + (1+z)*u*(1+u) = 0)
    (hr : z*u^3 + (1+z)*u*(1+u) = 0) : False := by
  have hzu : z*u^3 = 1 := by linear_combination hr - h
  have h5 : 1 + u + u^2 + u^3 + u^4 = 0 := by
    linear_combination u^2 * h - (1+u) * hzu
  have hpow : u^5 = 1 := by linear_combination (u-1)*h5
  have hz : z^5 = 1 := by
    have ha := congrArg (fun a : ℂ => a^5) hzu
    change (z*u^3)^5 = (1:ℂ)^5 at ha
    rw [mul_pow, ← pow_mul, show (3:ℕ)*5 = 5*3 by decide, pow_mul,
        hpow, one_pow, mul_one, one_pow] at ha
    exact ha
  obtain ⟨k,hk⟩ := hn
  rw [hu,hk,pow_mul,hz,one_pow] at h5
  norm_num at h5

/-- The polynomial of the actual word has no complex unit-circle zero. -/
theorem no_unit_zero (z : ℂ) (n : ℕ) (hn : 5 ∣ n) (hz : ‖z‖ = 1) :
    1 + (1+z)*(z^n+(z^n)^2) ≠ 0 := by
  intro h
  have hz' : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hu : z^n * (starRingEnd ℂ) (z^n) = 1 := by
    rw [map_pow, ← mul_pow, hz',one_pow]
  have hf : 1 + (1+z)*z^n*(1+z^n) = 0 := by linear_combination h
  have hi := congrArg (starRingEnd ℂ) hf
  simp only [map_add,map_one,map_mul,map_zero] at hi
  exact reciprocal_obstruction z (z^n) n hn rfl hf
    (clear_inverse z (z^n) _ _ hz' hu hi)

/-- Local change in the square for a lift from modulus 2^j to 2^(j+1). -/
theorem odd_step (a b t : ℤ) (ha : a = 2*b+1) :
    (a+4*t)^2 - a^2 = 8*t + 16*t*(b+t) := by rw [ha]; ring

theorem shared_cost (u v : ℝ) : (u+v)^2 ≤ 2*(u^2+v^2) := by
  nlinarith only [sq_nonneg (u-v)]

/-- Clearing the half-turn square congruence when Q divides M - A. -/
theorem half_turn {R : Type*} [CommRing R] (d e x A Q b : R)
    (hx : 2*x = e-d) (ha : x^2-A=Q*b) :
    d^2-4*A = e*(2*d-e) + 4*Q*b := by
  linear_combination -(2*x + (e-d)) * hx + 4 * ha

/-- The two limit inequalities exclude either extreme split. -/
theorem balanced (t : ℝ) (h : (1-t)^2/2 ≤ 2*t*(1-t))
    (h' : t^2/2 ≤ 2*t*(1-t)) : 1/5 ≤ t ∧ t ≤ 4/5 := by
  constructor
  · by_contra! ht
    nlinarith [sq_nonneg (t-1/5)]
  · by_contra! ht
    nlinarith [sq_nonneg (t-4/5)]

#print axioms half_turn
#print axioms balanced
#print axioms parity_obstruction
#print axioms evaluations
#print axioms two_targets
#print axioms clear_inverse
#print axioms reciprocal_obstruction
#print axioms no_unit_zero
#print axioms odd_step
#print axioms shared_cost
end A402459.Spectrum
