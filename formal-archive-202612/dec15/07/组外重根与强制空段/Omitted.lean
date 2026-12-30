import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

open Polynomial

namespace Omitted

theorem chooseGrid {p : ℕ} [Fact p.Prime] (r l N : ℕ)
    (lo : l * p^r ≤ N) (hi : N < p^(r+1)) :
    ¬ p ∣ N.choose (l * p^r) := by
  have hp : p.Prime := Fact.out
  induction r generalizing N with
  | zero =>
    simp only [pow_zero, mul_one, Nat.zero_add, pow_one] at lo hi ⊢
    exact hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt hi lo)
  | succ r ih =>
    rw [pow_succ, ← mul_assoc] at lo ⊢
    rw [pow_succ] at hi
    have hl := (Nat.le_div_iff_mul_le hp.pos).mpr lo
    have hh := (Nat.div_lt_iff_lt_mul hp.pos).mpr hi
    have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := N) (k := l*p^r*p) (p := p)
    rw [Nat.mul_mod_left, Nat.choose_zero_right, one_mul, Nat.mul_div_cancel _ hp.pos] at hm
    exact fun h => ih _ hl hh ((hm.dvd_iff (dvd_refl p)).mp h)

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

theorem adjacent (ρ : R →+* k) (a b y t : R) (hy : y ≠ 0)
    (hπ : ρ y = 0) (hb : ρ b ≠ 0)
    (ha : ρ a ≠ 0 ∨ ∃ u, a = y^2 * u) :
    a + b*y + y^2*t ≠ 0 := by
  intro h
  rcases ha with ha | ⟨u, hu⟩
  · apply ha
    simpa [hπ] using congrArg ρ h
  · have he : y * (y*u + b + y*t) = 0 := by rw [← h, hu]; ring
    have hf := (mul_eq_zero.mp he).resolve_left hy
    apply hb
    simpa [hπ] using congrArg ρ hf

omit [IsDomain R] in
theorem repeatedResidue (ρ : R →+* k) (u w c n m e : R)
    (hn : ρ n = 1) (hm : ρ m = 0) (hu : ρ u ≠ 0)
    (hc : ρ c = -ρ u) (he : ρ e = 0)
    (h : (m+1)*w+n*c+e=0) : ρ w = ρ u ∧ ρ w ≠ 0 := by
  have hr : ρ w + -ρ u = 0 := by simpa [hn, hm, hc, he] using congrArg ρ h
  rw [← sub_eq_add_neg] at hr
  have hw := sub_eq_zero.mp hr
  exact ⟨hw, hw ▸ hu⟩

theorem countBound (q m r : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ m)
    (h : m + (m-1) + r ≤ q-1) : 2*m < q ∧ r ≤ q-2*m := by omega

theorem degreeConflict {K : Type*} [Field K] [Algebra ℚ K] (z : K)
    (L : ℚ[X]) (D : ℕ) (hd : L.natDegree < D) (h0 : L.coeff 0 ≠ 0)
    (hz : aeval z L = 0) (hl : D ≤ (minpoly ℚ z).natDegree) : False := by
  have hn : L ≠ 0 := by intro h; simp [h] at h0
  exact (not_lt_of_ge hl) (lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd ℚ z hz) hn) hd)

end Omitted
#print axioms Omitted.chooseGrid
#print axioms Omitted.adjacent
#print axioms Omitted.repeatedResidue
#print axioms Omitted.countBound
#print axioms Omitted.degreeConflict
