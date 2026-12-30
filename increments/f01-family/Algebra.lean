import Unique

namespace F01

def phase (n : ℕ) := decide (n % 4 = 1 ∨ n % 4 = 2)

/-- Distance from the origin has weight v, distance from the tip has weight u.
The parameter P is an arbitrary eight-phase front. -/
def inside (u v : ℤ) (n : ℕ) : ℤ :=
  u^(n-1) * (u + if phase n then v else 0)

def model (u v : ℤ) (P : ℕ → ℤ) (n : ℕ) : ℤ :=
  inside u v n + v^(n-15) * P (n%8)

def weightedLaw (u v : ℤ) (f : ℕ → ℤ) :=
  Law u ((u:ℚ)^2) ((u:ℚ)^3) ((v:ℚ)^8) ((v:ℚ)^8*u)
    ((v:ℚ)^8*(u:ℚ)^2) ((v:ℚ)^8*(u:ℚ)^3) f

lemma two (u v : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    inside u v (n+2) + u^2 * inside u v n = u^(n+1) * (2*u+v) := by
  have h : phase (n+2) = !phase n := by
    apply Bool.eq_iff_iff.mpr
    simp [phase]
    omega
  unfold inside
  rw [h, show n+2-1=n+1 by omega, show n+1=n-1+2 by omega, pow_add]
  cases phase n <;> simp <;> ring

lemma three (u v : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    inside u v (n+3) - u*inside u v (n+2) + u^2 * inside u v (n+1) -
      u^3 * inside u v n = 0 := by
  have h := two u v (n+1) (by omega)
  rw [pow_succ u (n+1)] at h
  linear_combination h - u * two u v n hn

lemma frontCancel (u v : ℤ) (P : ℕ → ℤ) (n : ℕ) (hn : 15 ≤ n) :
    model u v P (n+8) - v^8 * model u v P n =
    inside u v (n+8) - v^8 * inside u v n := by
  unfold model
  rw [show (n+8)%8 = n%8 by omega, show n+8-15=n-15+8 by omega, pow_add]
  ring

theorem annihilate (u v : ℤ) (P : ℕ → ℤ) : weightedLaw u v (model u v P) := by
  intro n h
  have eq : model u v P n =
      u*model u v P (n-1) - u^2*model u v P (n-2) + u^3*model u v P (n-3)
      + v^8*model u v P (n-8) - v^8*u*model u v P (n-9)
      + v^8*u^2*model u v P (n-10) - v^8*u^3*model u v P (n-11) := by
    have a := frontCancel u v P (n-8) (by omega)
    have b := frontCancel u v P (n-9) (by omega)
    have c := frontCancel u v P (n-10) (by omega)
    have d := frontCancel u v P (n-11) (by omega)
    have e := three u v (n-3) (by omega)
    have f := three u v (n-11) (by omega)
    rw [show n-8+8=n by omega] at a
    rw [show n-9+8=n-1 by omega] at b
    rw [show n-10+8=n-2 by omega] at c
    rw [show n-11+8=n-3 by omega] at d
    rw [show n-3+3=n by omega, show n-3+2=n-1 by omega, show n-3+1=n-2 by omega] at e
    rw [show n-11+3=n-8 by omega, show n-11+2=n-9 by omega, show n-11+1=n-10 by omega] at f
    linear_combination a - u*b + u^2*c - u^3*d + e - v^8*f
  exact_mod_cast eq

/-- For nonzero weights a wrong digit at position 1 is visible without a
positional uniqueness argument. The other digits may be arbitrary. -/
lemma observe (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) (b : Bool) (z : ℤ) :
    u^(n-1) * (u + if b then v else 0) + z = inside u v n + z ↔ b = phase n := by
  simp only [inside, add_left_inj, mul_right_inj' (pow_ne_zero (n-1) hu), add_right_inj]
  cases b <;> cases phase n <;> simp [hv, Ne.symm hv]

end F01
#print axioms F01.annihilate
#print axioms F01.observe
