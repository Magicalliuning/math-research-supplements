import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

namespace ResidueMass

theorem bridge {u i k : ℕ} (hi : i ≤ u) (hk : k ≤ i) :
    u.choose k * (u-k).choose (u-i) = u.choose i * i.choose k := by
  have hh : u-i = u-k-(i-k) := by omega
  rw [hh, Nat.choose_symm (show i-k ≤ u-k by omega), Nat.choose_mul hk]

theorem reindex {R : Type*} [CommRing R] {u i : ℕ} (hi : i ≤ u) (a : ℕ → R) (z : R)
    (h : ∑ k ∈ Finset.range (i+1), (i.choose k:R) * a k * z^(i-k) = 0) :
    ∑ k ∈ Finset.range (i+1),
      (u.choose k:R) * a k * ((u-k).choose (u-i):R) * z^(i-k) = 0 := by
  calc
    _ = (u.choose i : R) * ∑ k ∈ Finset.range (i+1),
        (i.choose k:R) * a k * z^(i-k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have he := congrArg (Nat.cast : ℕ → R) (bridge hi (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      simp only [Nat.cast_mul] at he
      calc
        _ = ((u.choose k : R) * ((u-k).choose (u-i):R)) * (a k * z^(i-k)) := by ring
        _ = _ := by rw [he]; ring
    _ = 0 := by rw [h, mul_zero]

theorem keepRoot {R : Type*} [CommRing R] [IsDomain R] {z y : R} {n u : ℕ}
    (h : z^(n-u)*y = 0) (hzero : z = 0 → y = 0) : y = 0 := by
  by_cases hz : z = 0
  · exact hzero hz
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)

theorem charge (s j r M N B q : ℚ) (hq : 0 ≤ q) (hle : q ≤ 1)
    (hn : 0 ≤ N) (hr : 0 ≤ r) (hs : s*r ≤ M) (hsj : q*j ≤ s)
    (hc : B ≤ j*r+N) : q*B ≤ M+N := by
  calc
    _ ≤ q*(j*r+N) := mul_le_mul_of_nonneg_left hc hq
    _ = (q*j)*r + q*N := by ring
    _ ≤ M+N := add_le_add ((mul_le_mul_of_nonneg_right hsj hr).trans hs)
        (by simpa using mul_le_mul_of_nonneg_right hle hn)

theorem endChoice {n L m j i : ℕ} (hl : L < m) (hi : i < n)
    (hm : min i (n-i) = m) (hj : j ≤ i) (hjL : L < j)
    (hu : min j (n-j) ≤ m) :
    L < min j (n-j) ∧ (n-j < j → min j (n-j) = m) := by omega

theorem gap {L s j : ℕ} (hg : s ≤ L ∨ j ≤ s) (hs : s < j) : s ≤ L := by omega

theorem shortCost {x u s t : ℚ} (hu : t*x ≤ u) (hs : t*u ≤ s) (ht : 0 ≤ t) :
    t^2*x ≤ s := by
  rw [pow_two,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu ht).trans hs

theorem repeated (a : ℕ) (ha : 2 ≤ a) : a ≤ 2*(a-1) := by omega

end ResidueMass
#print axioms ResidueMass.bridge
#print axioms ResidueMass.reindex
#print axioms ResidueMass.keepRoot
#print axioms ResidueMass.charge
#print axioms ResidueMass.endChoice
#print axioms ResidueMass.gap
#print axioms ResidueMass.shortCost
#print axioms ResidueMass.repeated
