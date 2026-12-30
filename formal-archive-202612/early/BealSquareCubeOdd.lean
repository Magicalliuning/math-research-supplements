import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealSquareCubeOdd

/-- Only the absolute square coordinate of a nonzero primitive solution is needed. -/
def SquareCoordinates (n : ℕ) (values : List ℕ) : Prop :=
  ∀ s t w : ℤ, s ≠ 0 → t ≠ 0 → w ≠ 0 → s.natAbs.Coprime t.natAbs →
    s ^ 2 + t ^ 3 = w ^ n → s.natAbs ∈ values

/-- A prime occurring once in `s` occurs twice in `s²`. This certificate
also works when `a` is itself a square and the presented exponent is odd. -/
private theorem incompatible {s a e q : ℕ} (he : 2 < e) (hq : q.Prime)
    (divides : q ∣ s ^ 2) (outside : ¬ q ^ 3 ∣ s ^ 2) : a ^ e ≠ s ^ 2 := by
  intro eqn
  have qa := hq.dvd_of_dvd_pow (eqn ▸ divides : q ∣ a ^ e)
  exact outside (eqn ▸ (pow_dvd_pow_of_dvd qa 3).trans (pow_dvd_pow a (by omega : 3 ≤ e)))

/-- Each prime of the square root has valuation at least two. -/
theorem square_root_prime_square {q a e s : ℕ} (hq : q.Prime) (he : 2 < e)
    (ha : a ≠ 0) (hs : q ∣ s) (square : a ^ e = s ^ 2) : q ^ 2 ∣ s := by
  have sn : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero e ha (by simpa using square)
  have v := congrArg (fun n : ℕ => n.factorization q) square
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at v
  have pos : 0 < s.factorization q := (Nat.Prime.factorization_pos_of_dvd hq sn hs)
  have apos : 0 < a.factorization q := by
    by_contra! h
    have az : a.factorization q = 0 := by omega
    rw [az, mul_zero] at v
    omega
  have lo : 3 ≤ e * a.factorization q := by
    simpa using Nat.mul_le_mul (by omega : 3 ≤ e) (by omega : 1 ≤ a.factorization q)
  exact (hq.pow_dvd_iff_le_factorization sn).mpr (by omega)

/-- Nonzero square coordinates from the seventh- and ninth-power lists,
the absolute square coordinate of the exceptional eighth-power solution,
and the Catalan coordinate. -/
def knownCoordinates : List ℕ := [3, 71, 2213459, 15312283, 21063928, 13, 30042907]

theorem no_high_power {a e s : ℕ} (he : 2 < e) (hs : s ∈ knownCoordinates) :
    a ^ e ≠ s ^ 2 := by
  simp only [knownCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact incompatible (q := 3) he (by decide) (by decide) (by decide)
  · exact incompatible (q := 71) he (by decide) (by decide) (by decide)
  · exact incompatible (q := 479) he (by norm_num) (by decide) (by decide)
  · exact incompatible (q := 7) he (by decide) (by decide) (by decide)
  · exact incompatible (q := 79) he (by decide) (by decide) (by decide)
  · exact incompatible (q := 13) he (by decide) (by decide) (by decide)
  · exact incompatible (q := 109) he (by decide) (by decide) (by decide)

/-- The three possible right-hand terms. The cube and the odd power can
absorb either sign; the square always has positive coefficient. -/
theorem exclude_three_positions {n a e s t w : ℕ} {values : List ℕ}
    (classify : SquareCoordinates n values) (included : ∀ u ∈ values, u ∈ knownCoordinates)
    (hn : Odd n) (he : 2 < e) (hs : 0 < s) (ht : 0 < t) (hw : 0 < w)
    (cop : s.Coprime t) (square : a ^ e = s ^ 2) :
    ¬ (s ^ 2 + t ^ 3 = w ^ n ∨ s ^ 2 + w ^ n = t ^ 3 ∨ t ^ 3 + w ^ n = s ^ 2) := by
  have eliminate (v z : ℤ) (hv : v ≠ 0) (hz : z ≠ 0) (absV : v.natAbs = t)
      (eqn : (s : ℤ) ^ 2 + v ^ 3 = z ^ n) : False := by
    have mem := classify s v z (by exact_mod_cast hs.ne') hv hz (by simpa [absV] using cop) eqn
    exact no_high_power he (included s (by simpa using mem)) square
  have tn : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  have wn : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  rintro (h | h | h)
  · apply eliminate t w tn wn rfl
    exact_mod_cast h
  · apply eliminate (-(t : ℤ)) (-(w : ℤ)) (neg_ne_zero.mpr tn) (neg_ne_zero.mpr wn) (by simp)
    have h' : (s : ℤ) ^ 2 + (w : ℤ) ^ n = (t : ℤ) ^ 3 := by exact_mod_cast h
    rw [hn.neg_pow]
    linarith [show (-(t : ℤ)) ^ 3 = -(t : ℤ) ^ 3 by ring]
  · apply eliminate (-(t : ℤ)) w (neg_ne_zero.mpr tn) wn (by simp)
    have h' : (t : ℤ) ^ 3 + (w : ℤ) ^ n = (s : ℤ) ^ 2 := by exact_mod_cast h
    linarith [show (-(t : ℤ)) ^ 3 = -(t : ℤ) ^ 3 by ring]

/-- The original terms can have any exponents. In particular the term that
is a square can have an odd displayed exponent and a square base. -/
theorem exclude_original_terms {n a b c e f g s t w : ℕ} {values : List ℕ}
    (classify : SquareCoordinates n values) (included : ∀ u ∈ values, u ∈ knownCoordinates)
    (hn : Odd n) (he : 2 < e) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (cop : a.Coprime b) (square : a ^ e = s ^ 2) (cube : b ^ f = t ^ 3)
    (oddPower : c ^ g = w ^ n) :
    ¬ (a ^ e + b ^ f = c ^ g ∨ a ^ e + c ^ g = b ^ f ∨ b ^ f + c ^ g = a ^ e) := by
  have posS : 0 < s ^ 2 := square ▸ Nat.pow_pos ha
  have posT : 0 < t ^ 3 := cube ▸ Nat.pow_pos hb
  have posW : 0 < w ^ n := oddPower ▸ Nat.pow_pos hc
  have n0 : n ≠ 0 := hn.pos.ne'
  have copST : (s ^ 2).Coprime (t ^ 3) := by
    rw [← square, ← cube]
    exact (cop.pow_left e).pow_right f
  rw [Nat.coprime_pow_left_iff (by decide : 0 < 2),
    Nat.coprime_pow_right_iff (by decide : 0 < 3)] at copST
  rw [square, cube, oddPower]
  apply exclude_three_positions classify included hn he _ _ _ copST square
  · by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at posS
  · by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at posT
  · by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, n0] at posW

/-- FNS Tables 1--3 give these local alternatives for curve 96a1,
which is forced when `3 ∣ w` in `s²+b³=wᵖ`, `p ≥ 11` prime. The
classification itself is an explicit input. -/
theorem cube_exponent_at_three {a e s v f : ℕ} {b : ℤ} (ha : a ≠ 0)
    (he : 2 < e) (hf : 2 < f) (square : a ^ e = s ^ 2)
    (cube : v ^ f = b.natAbs ^ 3) (atThree : b % 3 = 2)
    (atTwo : s % 4 = 2 ∨ b % 8 = 2) :
    b % 24 = 2 ∧ f = 3 ∧ v = b.natAbs := by
  have b8 : b % 8 = 2 := by
    rcases atTwo with h | h
    · have h4 := square_root_prime_square Nat.prime_two he ha (by omega : 2 ∣ s) square
      norm_num at h4
      omega
    · exact h
  have two : 2 ∣ b.natAbs := by cases b <;> simp_all <;> omega
  have four : ¬ 4 ∣ b.natAbs := by cases b <;> simp_all <;> omega
  have bn : b.natAbs ≠ 0 := by intro h; exact four (h ▸ dvd_zero _)
  have val : b.natAbs.factorization 2 = 1 := by
    have pos := Nat.prime_two.factorization_pos_of_dvd bn two
    have small : ¬ 2 ≤ b.natAbs.factorization 2 := fun h =>
      four ((Nat.prime_two.pow_dvd_iff_le_factorization bn).mpr h)
    omega
  have vEq := congrArg (fun n : ℕ => n.factorization 2) cube
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, val, mul_one] at vEq
  have vn : 0 < v.factorization 2 := by
    by_contra! h
    have vz : v.factorization 2 = 0 := by omega
    simp [vz] at vEq
  have le : f ≤ f * v.factorization 2 := by
    simpa using Nat.mul_le_mul_left f (show 1 ≤ v.factorization 2 from vn)
  obtain rfl : f = 3 := by omega
  exact ⟨by omega, rfl, (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp cube⟩

/-- From FNS Corollary 3.3 and Tables 1--3. With an even cube root and
an original exponent greater than three, the 27a1 case is forced. -/
theorem even_cube_large_exponent {a e s v f : ℕ} {b : ℤ}
    (ha : a ≠ 0) (he : 2 < e) (hf : 3 < f) (square : a ^ e = s ^ 2)
    (cube : v ^ f = b.natAbs ^ 3) (evenB : 2 ∣ b) (noFour : b % 8 ≠ 4)
    (atThree : 8 ∣ b → (3 ∣ s ∧ ¬ 9 ∣ s) ∨ 3 ∣ b) : 24 ∣ b := by
  have eight : 8 ∣ b := by
    by_contra h
    have two : 2 ∣ b.natAbs := by cases b <;> simp_all <;> omega
    have four : ¬ 4 ∣ b.natAbs := by cases b <;> simp_all <;> omega
    have bn : b.natAbs ≠ 0 := by intro z; exact four (z ▸ dvd_zero _)
    have lo := Nat.prime_two.factorization_pos_of_dvd bn two
    have hi : ¬ 2 ≤ b.natAbs.factorization 2 := fun k =>
      four ((Nat.prime_two.pow_dvd_iff_le_factorization bn).mpr k)
    have one : b.natAbs.factorization 2 = 1 := by omega
    have eqn := congrArg (fun n : ℕ => n.factorization 2) cube
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, one, mul_one] at eqn
    have nz : v.factorization 2 ≠ 0 := by intro hz; simp [hz] at eqn
    have le : f ≤ f * v.factorization 2 := by
      simpa using Nat.mul_le_mul_left f (by omega : 1 ≤ v.factorization 2)
    omega
  rcases atThree eight with ⟨d, nd⟩ | d
  · exact False.elim (nd (square_root_prime_square (by decide : Nat.Prime 3) he ha d square))
  · omega

/-- In each CM branch the prime factors of the signed right-hand root
are all ±1 modulo `p`. The extra `p` in the exponent lifts this to `p²`. -/
theorem square_cube_mod_prime_sq {s b w : ℤ} {p : ℕ}
    (hp : Odd p) (eqn : s ^ 2 + b ^ 3 = w ^ p)
    (residue : (p : ℤ) ∣ w - 1 ∨ (p : ℤ) ∣ w + 1) :
    (p : ℤ) ^ 2 ∣ s ^ 2 + b ^ 3 - 1 ∨ (p : ℤ) ^ 2 ∣ s ^ 2 + b ^ 3 + 1 := by
  have first (x : ℤ) (h : (p : ℤ) ∣ x - 1) : (p : ℤ) ^ 2 ∣ x ^ p - 1 := by
    obtain ⟨k, hk⟩ := h
    have hx : x = 1 + p * k := by linarith
    have expand (m : ℕ) : ∃ t : ℤ, x ^ m = 1 + m * (p : ℤ) * k + (p : ℤ) ^ 2 * t := by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨t, ht⟩ := ih
        refine ⟨m * k ^ 2 + t * (1 + p * k), ?_⟩
        rw [pow_succ, ht, hx, Nat.cast_add_one]
        ring
    obtain ⟨t, ht⟩ := expand p
    exact ⟨k + t, by rw [ht]; ring⟩
  rw [eqn]
  rcases residue with hi | hi
  · exact Or.inl (first w hi)
  · obtain ⟨k, hk⟩ := hi
    obtain ⟨u, hu⟩ := first (-w) ⟨-k, by linarith⟩
    rw [hp.neg_pow] at hu
    exact Or.inr ⟨-u, by linarith⟩

/-- The norm of a non-real Gaussian integer congruent to 1 modulo `p`.
For a split prime of odd norm the shortest imaginary displacement is
impossible when the real coordinate stays equal to 1. -/
theorem gaussian_split_lower {p u v q : ℤ} (hp : 3 ≤ p) (oddP : p % 2 = 1)
    (oddQ : q % 2 = 1) (vn : v ≠ 0) (norm : q = (1 + p*u)^2 + (p*v)^2) :
    2*p^2 - 2*p + 1 ≤ q := by
  have p0 : 0 ≤ p := by omega
  by_cases uz : u = 0
  · subst u
    simp only [mul_zero, add_zero, one_pow] at norm
    have ve : v % 2 = 0 := by
      by_contra h
      have vo : v % 2 = 1 := by omega
      have pk : p = 2*(p/2)+1 := by omega
      have vk : v = 2*(v/2)+1 := by omega
      have product : p*v = 2*(2*(p/2)*(v/2)+p/2+v/2)+1 := by
        calc
          p*v = (2*(p/2)+1)*(2*(v/2)+1) := congrArg₂ (· * ·) pk vk
          _ = _ := by ring
      let k := 2*(p/2)*(v/2)+p/2+v/2
      have qeven : 2 ∣ q := ⟨2*k^2+2*k+1, by rw [norm,product]; dsimp [k]; ring⟩
      omega
    have vs : 4 ≤ v^2 := by
      rcases (by omega : v ≤ -2 ∨ 2 ≤ v) with h | h
      · nlinarith [mul_nonneg (show 0 ≤ -v-2 by omega) (show 0 ≤ -v+2 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ v-2 by omega) (show 0 ≤ v+2 by omega)]
    nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ v^2-4 by omega), sq_nonneg p]
  · have imag : p^2 ≤ (p*v)^2 := by
      have vs : 1 ≤ v^2 := by have := sq_pos_of_ne_zero vn; omega
      nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ v^2-1 by omega)]
    rcases (by omega : u ≤ -1 ∨ 1 ≤ u) with h | h
    · have r := mul_nonneg p0 (show 0 ≤ -u-1 by omega)
      nlinarith [mul_nonneg (show 0 ≤ -(1+p*u)-(p-1) by nlinarith)
        (show 0 ≤ -(1+p*u)+(p-1) by nlinarith)]
    · have r := mul_nonneg p0 (show 0 ≤ u-1 by omega)
      nlinarith [mul_nonneg (show 0 ≤ (1+p*u)-(p-1) by nlinarith)
        (show 0 ≤ (1+p*u)+(p-1) by nlinarith)]

/-- Norm bound in the Eisenstein integers. At norm one for `u+vω`,
the smaller of the two possible outputs is divisible by three. -/
theorem eisenstein_split_lower {p u v q : ℤ} (hp : 5 ≤ p) (p3 : p % 3 = 2)
    (q3 : q % 3 = 1) (vn : v ≠ 0)
    (norm : q = (1+p*u)^2 - (1+p*u)*(p*v) + (p*v)^2) :
    p^2+p+1 ≤ q := by
  let N := u^2-u*v+v^2
  let L := 2*u-v
  have id : 4*N = L^2+3*v^2 := by dsimp [N,L]; ring
  have vs : 1 ≤ v^2 := by have := sq_pos_of_ne_zero vn; omega
  have Npos : 1 ≤ N := by nlinarith [sq_nonneg L]
  have qeq : q = 1+p*L+p^2*N := by rw [norm]; dsimp [N,L]; ring
  by_cases small : N = 1
  · rw [small] at id qeq
    have lr : -1 ≤ L ∧ L ≤ 1 := by
      constructor <;> by_contra! h
      · nlinarith [mul_nonneg (show 0 ≤ -L-2 by omega) (show 0 ≤ -L+2 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ L-2 by omega) (show 0 ≤ L+2 by omega)]
    have nz : L ≠ 0 := by intro h; rw [h] at id; norm_num at id; omega
    rcases (by omega : L = -1 ∨ L = 1) with h | h
    · rw [h] at qeq
      have pk : p = 3*(p/3)+2 := by omega
      have z : 3 ∣ q := by
        refine ⟨3*(p/3)^2+3*(p/3)+1, ?_⟩
        calc
          q = 1-p+p^2 := by linarith
          _ = 1-(3*(p/3)+2)+(3*(p/3)+2)^2 := congrArg (fun a : ℤ => 1-a+a^2) pk
          _ = _ := by ring
      omega
    · rw [h] at qeq
      linarith
  · have quad (x : ℤ) : 0 ≤ x*(x+1) := by
      rcases (by omega : 0 ≤ x ∨ x ≤ -1) with h | h
      · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have bound : 0 ≤ 2*N+L := by
      dsimp [N,L]; nlinarith [quad u, quad (u-v), sq_nonneg v]
    have step := mul_nonneg (show 0 ≤ p by omega) bound
    have large := mul_nonneg (show 0 ≤ N-2 by omega)
      (show 0 ≤ p^2-2*p by nlinarith [mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ p-2 by omega)])
    nlinarith [mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ p-5 by omega)]

#print axioms no_high_power
#print axioms square_root_prime_square
#print axioms exclude_three_positions
#print axioms exclude_original_terms
#print axioms cube_exponent_at_three
#print axioms even_cube_large_exponent
#print axioms square_cube_mod_prime_sq
#print axioms gaussian_split_lower
#print axioms eisenstein_split_lower

end BealSquareCubeOdd
