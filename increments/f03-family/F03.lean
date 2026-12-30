import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace F03

def clock (m n : ℕ) := m*n + (m-1)

def Orbit (m : ℕ) (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 1 ≤ n →
    a (n+1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (clock m n) : ℤ))

variable {m : ℕ} {a : ℕ → ℕ}

theorem clock_add (m n x : ℕ) :
    clock m (n+x) = clock m n + m*x := by unfold clock; ring

theorem change_gcd (m n x : ℕ) :
    Nat.gcd x (clock m n) = Nat.gcd x (clock m (n+x)) := by
  rw [clock_add, Nat.gcd_add_mul_right_right]

theorem step (ha : Orbit m a) {n : ℕ} (hn : 1 ≤ n) (hp : 0 < a n) :
    a (n+1) = a n - Nat.gcd (a n) (clock m (n+a n)) := by
  rw [ha.2 n hn, ← change_gcd]
  rw [← Int.ofNat_sub (Nat.gcd_le_left _ hp)]
  rfl

/-- The entire terminal segment, including its zero, is determined by the
    least factor test at its initial height. -/
theorem terminal (ha : Orbit m a) {n : ℕ} (hn : 1 ≤ n)
    (ht : 1 < clock m (n+a n)) :
    (∀ j ≤ a n, a (n+j) = a n-j) ↔ a n < (clock m (n+a n)).minFac := by
  let T := clock m (n+a n)
  constructor
  · intro h
    by_contra! hle
    let p := T.minFac
    have hp : 2 ≤ p := (Nat.minFac_prime (show T ≠ 1 from ne_of_gt ht)).two_le
    have hpn : p ≤ a n := hle
    let j := a n - p
    have h1 : a (n+j) = p := (h j (by omega)).trans (by omega)
    have h2 := h (j+1) (by omega)
    have hs := step ha (n := n+j) (by omega) (by omega)
    rw [h1, show n+j+p = n+a n by omega, Nat.gcd_eq_left (Nat.minFac_dvd T)] at hs
    rw [← Nat.add_assoc] at h2
    omega
  · intro h j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hv := ih (by omega)
      have hs := step ha (n := n+j) (by omega) (by omega)
      rw [show n+j+a (n+j) = n+a n by omega] at hs
      have hg : Nat.gcd (a (n+j)) T = 1 := by
        have hgpos := Nat.gcd_pos_of_pos_left T (show 0 < a (n+j) by omega)
        have hgle := Nat.gcd_le_left T (show 0 < a (n+j) by omega)
        by_contra he
        have hi := Nat.minFac_le_of_dvd (show 2 ≤ Nat.gcd (a (n+j)) T by omega)
          (Nat.gcd_dvd_right _ _)
        exact (not_le.mpr h) (hi.trans (by omega))
      rw [hg] at hs
      rw [← Nat.add_assoc]
      omega

#print axioms terminal
end F03
