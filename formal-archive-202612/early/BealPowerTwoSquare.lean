import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The even output exponent, square summand case in the power-of-two
branch. The difference of squares yields two coprime odd powers. -/

namespace BealPowerTwoSquare

private theorem odd_quotient {u v : ℕ} (hu : Odd u) (hv : Odd v) (hle : v ≤ u) (k : ℕ) :
    ∃ w : ℕ, Odd w ∧ u ^ (2*k+1) + v ^ (2*k+1) = (u+v)*w := by
  induction k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, eqn⟩ := ih
    let n := 2*k+1
    have de : u - v + v = u := Nat.sub_add_cancel hle
    refine ⟨v ^ 2 * w + u ^ n * (u-v), ((hv.pow (n := 2)).mul hw).add_even
      ((hu.tsub_odd hv).mul_left _), ?_⟩
    rw [show 2*(k+1)+1 = n+2 by dsimp [n]; omega, pow_add u n 2, pow_add v n 2]
    have factor : (u+v)*(u-v) + v^2 = u^2 := by nlinarith only [congrArg (· ^ 2) de, de]
    change u ^ n + v ^ n = (u+v)*w at eqn
    nlinarith only [congrArg (· * u ^ n) factor, congrArg (· * v ^ 2) eqn]

private theorem no_odd_powers {u v n m : ℕ} (hu : Odd u) (hv : Odd v)
    (hlt : v < u) (hn : Odd n) (hn1 : 1 < n) : u ^ n + v ^ n ≠ 2 ^ m := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨w, hw, eqn⟩ := odd_quotient hu hv hlt.le k
  intro total
  have hd : w ∣ 2 ^ m := total ▸ eqn ▸ dvd_mul_left w (u+v)
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases j with
  | succ j => rw [pow_succ, Nat.odd_iff] at hw; omega
  | zero =>
    simp only [pow_zero, mul_one] at eqn
    have h1 : 1 < u := by have := hv.pos; omega
    have big : u < u ^ (2*k+1) := by
      simpa using (Nat.pow_lt_pow_right h1 hn1)
    have small : v ≤ v ^ (2*k+1) := Nat.le_self_pow (by omega) _
    omega

/-- An odd square and an odd power of exponent greater than one cannot
sum to the square of a positive power of two. -/
theorem no_square {a b t n : ℕ} (ha : Odd a) (hb : Odd b)
    (ht : 0 < t) (hn : Odd n) (hn1 : 1 < n) :
    a^2 + b^n ≠ (2^t)^2 := by
  intro eqn
  let s : ℕ := 2^t
  have bpos : 0 < b^n := Nat.pow_pos hb.pos
  have asmall : a < s := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    change a ^ 2 < (2 ^ t) ^ 2
    omega
  let L := s-a
  let H := s+a
  have restore : L+a = s := Nat.sub_add_cancel asmall.le
  have sum : L+H = 2^(t+1) := by rw [pow_succ]; change (s-a)+(s+a)=s*2; omega
  have product : L*H = b^n := by
    change a ^ 2 + b ^ n = s ^ 2 at eqn
    change L * (s+a) = b ^ n
    nlinarith only [eqn, restore, congrArg (· ^ 2) restore, congrArg (L * ·) restore]
  have evenS : Even s := even_iff_two_dvd.mpr (dvd_pow_self 2 ht.ne')
  have hH : Odd H := evenS.add_odd ha
  have hL : Odd L := Nat.Even.sub_odd asmall.le evenS ha
  have cop : L.Coprime H := by
    apply Nat.coprime_of_dvd
    intro p hp pl ph
    have pd : p ∣ 2 ^ (t+1) := sum ▸ dvd_add pl ph
    obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow pd)
    rw [Nat.odd_iff] at hH
    omega
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ) (show IsUnit (Nat.gcd L H) by
    rw [cop.gcd_eq_one]; exact isUnit_one) product
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ) (show IsUnit (Nat.gcd H L) by
    rw [cop.symm.gcd_eq_one]; exact isUnit_one) (mul_comm L H ▸ product)
  have ltLH : L < H := by dsimp [L,H]; have := ha.pos; omega
  rw [hu, hv] at ltLH sum
  rw [hu] at hH
  rw [hv] at hL
  exact no_odd_powers ((Nat.odd_pow_iff (by omega)).mp hH)
    ((Nat.odd_pow_iff (by omega)).mp hL) ((Nat.pow_lt_pow_iff_left (by omega)).mp ltLH)
    hn hn1 (by simpa [add_comm] using sum)

/-- If either input exponent is even and the output exponent is even,
the two odd bases cannot sum in powers to a power of two. -/
theorem even_input_even_output {a b x y k : ℕ} (ha : Odd a) (hb : Odd b)
    (hx : 1 < x) (hy : 1 < y) (hk : 0 < k) (hek : Even k) (he : Even x ∨ Even y) :
    a ^ x + b ^ y ≠ 2 ^ k := by
  obtain ⟨t, rfl⟩ := hek
  have ht : 0 < t := by omega
  have square {u i : ℕ} : u ^ (i+i) = (u^i)^2 := by rw [pow_add, pow_two]
  rw [square]
  have left_case {u v i n : ℕ} (ou : Odd u) (ov : Odd v) (ei : Even i) (hn : 1 < n) :
      u ^ i + v ^ n ≠ (2^t)^2 := by
    obtain ⟨j, rfl⟩ := ei
    rw [square]
    obtain en | on := Nat.even_or_odd n
    · obtain ⟨l, rfl⟩ := en
      rw [square]
      obtain ⟨r, hu⟩ := ou.pow (n := j)
      obtain ⟨s, hv⟩ := ov.pow (n := l)
      obtain ⟨d, hd⟩ := dvd_pow_self 2 ht.ne'
      rw [hu, hv, hd]
      intro eqn
      have bad : 4 * (r^2 + r + s^2 + s) + 2 = 4 * d^2 := by nlinarith only [eqn]
      omega
    · exact no_square ou.pow ov ht on hn
  rcases he with ex | ey
  · exact left_case ha hb ex hy
  · simpa only [add_comm (a ^ x)] using left_case hb ha ey hx

/-- Exactly the square-root coordinate information needed from the
Cohn–Le classification and Bennett–Skinner, Theorem 8.4. -/
structure SquareClassifications : Prop where
  cohnLe {s d k n : ℕ} : 0 < s → 1 < d → Odd d → 0 < k → 2 < n →
    s^2 + 2^k = d^n → s = 5 ∨ s = 7 ∨ s = 11
  bennettSkinnerSum {s d k n : ℕ} : 0 < s → 1 < d → Odd d → 1 < n →
    s^2 + d^n = 2^k → s = 13
  bennettSkinnerDifference {s d k n : ℕ} : 0 < s → 1 < d → Odd d → 1 < k → 2 < n →
    2^k + d^n = s^2 → s = 71

private theorem square_root_not_prime {a n s : ℕ} (hn : 2 < n) (eqn : a^n = s^2) :
    ¬ s.Prime := by
  intro hs
  have e := congrArg (fun v : ℕ => v.factorization s) eqn
  rw [Nat.factorization_pow_self hs, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul] at e
  have hd : n ∣ 2 := ⟨a.factorization s, e.symm⟩
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) hd)

/-- In any placement of the power of two, the chosen odd Beal term
cannot be a square, conditional on the published classifications. The
other odd base is assumed greater than one, as required in Theorem 8.4. -/
theorem nonsquare_of_classifications (known : SquareClassifications) {a b x y k : ℕ}
    (ha : 0 < a) (hb : 1 < b) (ob : Odd b) (hx : 2 < x) (hy : 2 < y) (hk : 2 < k)
    (eqn : a^x + 2^k = b^y ∨ a^x + b^y = 2^k ∨ 2^k + b^y = a^x) :
    ¬ ∃ s : ℕ, a^x = s^2 := by
  rintro ⟨s, hs⟩
  have sPos : 0 < s := by
    have hp := Nat.pow_pos (n := x) ha
    by_contra! h
    have : s = 0 := by omega
    simp [this] at hs
    omega
  have composite := square_root_not_prime hx hs
  rw [hs] at eqn
  rcases eqn with eqn | eqn | eqn
  · rcases known.cohnLe sPos hb ob (by omega) hy eqn with rfl | rfl | rfl <;>
      exact composite (by decide)
  · obtain rfl := known.bennettSkinnerSum sPos hb ob (by omega) eqn
    exact composite (by decide)
  · obtain rfl := known.bennettSkinnerDifference sPos hb ob (by omega) hy eqn
    exact composite (by decide)

end BealPowerTwoSquare
