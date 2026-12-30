import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Descent of primitive norms

Write ω² = t ω - c. If a rational prime ℓ divides a represented norm
and is itself represented by the same order, one can divide the vector
by an element of norm ℓ or its conjugate while keeping primitivity.
-/

namespace SerreUniformity

def orderNorm (t c x y : ℤ) := x ^ 2 + t * x * y + c * y ^ 2

private theorem divide_aligned {t c u v x y l : ℤ}
    (hl : Prime l) (hn : orderNorm t c u v = l) (halign : l ∣ u * y - v * x) :
    ∃ a b : ℤ, x = u * a - c * v * b ∧ y = v * a + (u + t * v) * b ∧
      orderNorm t c x y = l * orderNorm t c a b := by
  unfold orderNorm at hn
  have hv : ¬ l ∣ v := by
    intro h
    have hu : l ∣ u := by
      suffices hh : l ∣ u ^ 2 by
        rw [sq] at hh
        exact (hl.dvd_or_dvd hh).elim id id
      rw [show u ^ 2 = l - (t * u * v + c * v ^ 2) by linarith]
      exact dvd_sub (dvd_refl _) (dvd_add (dvd_mul_of_dvd_right h _)
        (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _))
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := h
    rw [hi, hj] at hn
    have he : l * (l * (i ^ 2 + t * i * j + c * j ^ 2)) = l * 1 := by
      linear_combination hn
    exact hl.not_unit (isUnit_of_dvd_one ⟨_, (mul_left_cancel₀ hl.ne_zero he).symm⟩)
  let A := (u + t * v) * x + c * v * y
  have ha : l ∣ A := by
    suffices hh : l ∣ v * A from (hl.dvd_or_dvd hh).resolve_left hv
    rw [show v * A = l * y - (u + t * v) * (u * y - v * x) by
      unfold A; linear_combination y * hn]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right halign _)
  obtain ⟨a, hA⟩ := ha
  obtain ⟨b, hB⟩ := halign
  unfold A at hA
  have hx : x = u * a - c * v * b := by
    apply mul_left_cancel₀ hl.ne_zero
    linear_combination u * hA - c * v * hB - x * hn
  have hy : y = v * a + (u + t * v) * b := by
    apply mul_left_cancel₀ hl.ne_zero
    linear_combination v * hA + (u + t * v) * hB - y * hn
  refine ⟨a, b, hx, hy, ?_⟩
  rw [hx, hy, ← hn]
  unfold orderNorm
  ring

theorem divide_prime_norm {t c x y u v l : ℤ} (hl : Prime l)
    (hn : orderNorm t c u v = l) (hd : l ∣ orderNorm t c x y) :
    ∃ a b : ℤ, orderNorm t c x y = l * orderNorm t c a b ∧
      ∀ p : ℤ, p ∣ a → p ∣ b → p ∣ x ∧ p ∣ y := by
  have hh : l ∣ (u * y - v * x) * ((u + t * v) * y - (-v) * x) := by
    rw [show (u * y - v * x) * ((u + t * v) * y - (-v) * x) =
          l * y ^ 2 - v ^ 2 * orderNorm t c x y by rw [← hn]; unfold orderNorm; ring]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
  have aux (s r : ℤ) (h : orderNorm t c s r = l) (ha : l ∣ s * y - r * x) :
      ∃ a b : ℤ, orderNorm t c x y = l * orderNorm t c a b ∧
        ∀ p : ℤ, p ∣ a → p ∣ b → p ∣ x ∧ p ∣ y := by
    obtain ⟨a, b, hx, hy, hv⟩ := divide_aligned hl h ha
    refine ⟨a, b, hv, fun p pa pb => ?_⟩
    rw [hx, hy]
    exact ⟨dvd_sub (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pb _),
      dvd_add (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pb _)⟩
  rcases hl.dvd_or_dvd hh with h | h
  · exact aux u v hn h
  · refine aux (u + t * v) (-v) ?_ h
    rw [← hn]
    unfold orderNorm
    ring

theorem strip_represented_factors (t c x y M : ℤ) (n : ℕ) (hn : 0 < n)
    (hxy : orderNorm t c x y = M * n)
    (split : ∀ l : ℕ, l.Prime → l ∣ n → ∃ u v : ℤ, orderNorm t c u v = l) :
    ∃ a b : ℤ, orderNorm t c a b = M ∧ ∀ p : ℤ, p ∣ a → p ∣ b → p ∣ x ∧ p ∣ y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst n
      exact ⟨x, y, by simpa using hxy, fun _ h k => ⟨h, k⟩⟩
    let l := n.minFac
    have hl : l.Prime := Nat.minFac_prime hn1
    obtain ⟨u, v, huv⟩ := split l hl (Nat.minFac_dvd n)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    change n = l * k at hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega)
    have hkn : k < n := by rw [hk]; exact lt_mul_of_one_lt_left hk0 hl.one_lt
    rw [hk, Nat.cast_mul, mul_left_comm M] at hxy
    have hl' := Nat.prime_iff_prime_int.mp hl
    obtain ⟨r, s, he, hp⟩ := divide_prime_norm hl' huv (show (l : ℤ) ∣ orderNorm t c x y from
      ⟨_, hxy⟩)
    obtain ⟨a, b, hnorm, hdiv⟩ := ih k hkn r s hk0 (mul_left_cancel₀ hl'.ne_zero (he.symm.trans hxy))
      (fun q hq hqk => split q hq (hk.symm ▸ dvd_mul_of_dvd_right hqk l))
    exact ⟨a, b, hnorm, fun p pa pb => (hdiv p pa pb).elim (hp p)⟩

#print axioms strip_represented_factors
end SerreUniformity
