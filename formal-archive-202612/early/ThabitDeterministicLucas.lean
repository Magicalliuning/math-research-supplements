import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import FormalConjectures.Wikipedia.ThabitNumber
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Data.Nat.MaxPowDiv

/-!
# Deterministic Lucas tests for the three numbers in Thābit’s rule

For each eligible exponent the seeds are explicit natural numbers. The sequence
starts with two Lucas triplings and continues with `x ↦ x² - 2`. The last theorem
identifies the still-open upstream existential with simultaneous zero residues.

The necessity and sufficiency arguments use the Lucas–Lehmer–Riesel principle.
The Jacobi-symbol computations below specify the seeds, including the case where
the first-kind Thābit exponent minus one has a large power of three as a factor.
-/

/- Lucas traces for the exponent `9 * 2^(k-2)`. -/
namespace ThabitLucas

def doubleTrace {S : Type*} [Ring S] : ℕ → S → S
  | 0, u => u
  | j+1, u => (doubleTrace j u)^2-2

def tripleTrace {S : Type*} [Ring S] (u : S) : S := u^3-3*u

def traceTest {S : Type*} [Ring S] (k : ℕ) (s : S) : S :=
  doubleTrace (k-2) (tripleTrace (tripleTrace s))

end ThabitLucas

namespace ThabitLucas

private theorem trace2 {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    (x+x⁻¹)^2-2 = x^2+(x^2)⁻¹ := by field_simp; ring

private theorem trace3 {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    tripleTrace (x+x⁻¹) = x^3+(x^3)⁻¹ := by unfold tripleTrace; field_simp; ring

private theorem double_spec {F : Type*} [Field F] {x : F} (hx : x ≠ 0) (j : ℕ) :
    doubleTrace j (x+x⁻¹) = x^(2^j)+(x^(2^j))⁻¹ := by
  induction j with
  | zero => simp [doubleTrace]
  | succ j ih => rw [doubleTrace, ih, trace2 (pow_ne_zero _ hx), pow_succ 2 j, pow_mul]

/-- The trace after two triplings and `k-2` doublings. -/
theorem traceTest_eq {F : Type*} [Field F] (k : ℕ) {x : F} (hx : x ≠ 0) :
    traceTest k (x+x⁻¹) = x^(9*2^(k-2))+(x^(9*2^(k-2)))⁻¹ := by
  rw [traceTest, trace3 hx, trace3 (pow_ne_zero _ hx), double_spec (pow_ne_zero _ (pow_ne_zero _ hx))]
  simp only [← pow_mul]

/-- Evaluation of the test commutes with reduction and extension of scalars. -/
theorem map_traceTest {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (k : ℕ) (s : A) :
    f (traceTest k s) = traceTest k (f s) := by
  have h (j : ℕ) (t : A) : f (doubleTrace j t) = doubleTrace j (f t) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [doubleTrace, map_sub, map_pow, map_ofNat, ih]
  simp only [traceTest, h, tripleTrace, map_sub, map_pow, map_mul, map_ofNat]

end ThabitLucas

/- Sufficiency of the Lucas trace test under the least-prime-factor bound. -/

namespace ThabitLucas

open Polynomial

private theorem exists_trace_lift {F : Type*} [Field F] [IsAlgClosed F] (t : F) :
    ∃ x : F, x ≠ 0 ∧ x + x⁻¹ = t := by
  let p : F[X] := C 1 * X^2 + C (-t) * X + C 1
  have hdeg : p.degree = 2 := degree_quadratic one_ne_zero
  obtain ⟨x, hroot⟩ := IsAlgClosed.exists_root p (by rw [hdeg]; decide)
  have heq : x^2 + -t * x + 1 = 0 := by simpa [IsRoot, p] using hroot
  have hx : x ≠ 0 := by rintro rfl; simp at heq
  refine ⟨x, hx, ?_⟩
  field_simp
  linear_combination heq

/-- Frobenius preserves the trace and hence fixes or inverts its lift. -/
private theorem frobenius_lift {F : Type*} [Field F] {d s : ℕ} [ExpChar F d]
    {x : F} (hx : x ≠ 0) (ht : x + x⁻¹ = (s : F)) : x^d = x ∨ x^d = x⁻¹ := by
  have hf := congrArg (frobenius F d) ht
  simp only [map_add, map_inv₀, map_natCast, frobenius_def] at hf
  have hprod : (x^d - x) * (x^d - x⁻¹) = 0 := calc
    _ = (x^d + (x^d)⁻¹ - (x + x⁻¹)) * x^d := by
      linear_combination (mul_inv_cancel₀ hx) - (inv_mul_cancel₀ (pow_ne_zero d hx))
    _ = 0 := by rw [hf, ht, sub_self, zero_mul]
  exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem order_of_zero_trace {F : Type*} [Field F] {x : F} (hx : x ≠ 0)
    (hneg : (-1 : F) ≠ 1) (j : ℕ) (ht : traceTest (j+2) (x + x⁻¹) = 0) :
    orderOf (x^9) = 2^(j+2) := by
  rw [traceTest_eq _ hx] at ht
  have hz : (x^9)^(2^j) + ((x^9)^(2^j))⁻¹ = 0 := by simpa only [Nat.add_sub_cancel, pow_mul] using ht
  have hhalf : (x^9)^(2^(j+1)) = -1 := by
    rw [pow_succ 2, pow_mul]
    have heq := congrArg (fun z : F => z * (x^9)^(2^j)) hz
    simp only [add_mul, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hx)), zero_mul] at heq
    linear_combination heq
  apply orderOf_eq_prime_pow (p := 2) (n := j+1)
  · exact fun h => hneg (hhalf.symm.trans h)
  · rw [pow_succ 2 (j+1), pow_mul, hhalf]; simp

/-- A zero trace certifies primality of an odd `N` below `(2^k - 1)^2`. -/
theorem prime_of_zero {N k s : ℕ} (hN : 2 < N) (hOdd : Odd N) (hk : 3 ≤ k)
    (hbound : N < (2^k-1)^2) (ht : traceTest k (s : ZMod N) = 0) : N.Prime := by
  let d := N.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdvd : d ∣ N := Nat.minFac_dvd N
  have hd2 : 2 < d := lt_of_le_of_ne hd.two_le (fun h => hOdd.not_two_dvd_nat (h ▸ hdvd))
  let : Fact d.Prime := ⟨hd⟩
  let : Fact (2 < d) := ⟨hd2⟩
  let F := AlgebraicClosure (ZMod d)
  let f := ZMod.castHom hdvd F
  have htF : traceTest k (s : F) = 0 := by
    simpa only [map_traceTest, map_natCast, map_zero] using congrArg f ht
  obtain ⟨x, hx, htrace⟩ := exists_trace_lift (s : F)
  obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  rw [← htrace] at htF
  have hord := order_of_zero_trace hx (CharP.neg_one_ne_one F d) j htF
  have hdiv : 2^(j+2) ∣ orderOf x := hord ▸ orderOf_pow_dvd (x := x) 9
  have hle : 2^(j+2) ≤ d+1 := by
    rcases frobenius_lift (d := d) hx htrace with hfix | hinv
    · have hpow : x^(d-1) = 1 := by
        apply mul_right_cancel₀ hx
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hfix, one_mul]
      have := Nat.le_of_dvd (show 0 < d-1 by omega) (hdiv.trans (orderOf_dvd_of_pow_eq_one hpow))
      omega
    · have hpow : x^(d+1) = 1 := by rw [pow_succ, hinv, inv_mul_cancel₀ hx]
      exact Nat.le_of_dvd (by omega) (hdiv.trans (orderOf_dvd_of_pow_eq_one hpow))
  by_contra hcomp
  have hsq : d^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (show 2^(j+2)-1 ≤ d by omega) 2).trans hsq)) hbound

end ThabitLucas

namespace ThabitLucas

/-- Euler's criterion determines Frobenius on either square root of an integer. -/
private theorem pow_root_eq_jacobi {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] (hodd : 2 * (p / 2) + 1 = p)
    (t : ℤ) {r : F} (hr : r ^ 2 = (t : F)) : r ^ p = (jacobiSym t p : F) * r := by
  have he := congrArg (algebraMap (ZMod p) F) (legendreSym.eq_pow p t)
  simp only [map_intCast, map_pow, jacobiSym.legendreSym.to_jacobiSym] at he
  calc
    r ^ p = r ^ (2 * (p / 2) + 1) := congrArg (r ^ ·) hodd.symm
    _ = _ := by rw [pow_succ, pow_mul, hr, ← he]

private theorem zero_of_prime_shape {N k s : ℕ} (hp : N.Prime)
    (hshape : N + 1 = 4 * (9 * 2 ^ (k - 2)) ∨ 3 * (N + 1) = 4 * (9 * 2 ^ (k - 2)))
    (hplus : jacobiSym ((s : ℤ) + 2) N = -1)
    (hminus : jacobiSym ((s : ℤ) - 2) N = 1) : traceTest k (s : ZMod N) = 0 := by
  let : Fact N.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod N)
  let m := 9 * 2 ^ (k - 2)
  change N + 1 = 4 * m ∨ 3 * (N + 1) = 4 * m at hshape
  have hodd : 2 * (N / 2) + 1 = N := by rcases hshape with h | h <;> omega
  have htwo : (2 : F) ≠ 0 := by
    have hge := hp.two_le
    exact_mod_cast (CharP.cast_eq_zero_iff F N 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((s : F) + 2) zero_lt_two
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq ((s : F) - 2) zero_lt_two
  have haN : a ^ N = -a := by
    have he := pow_root_eq_jacobi hodd ((s : ℤ) + 2) (r := a) (by simpa using ha)
    rw [hplus] at he
    calc
      a ^ N = ((-1 : ℤ) : F) * a := he
      _ = (-1 : F) * a := by norm_cast
      _ = -a := neg_one_mul a
  have hbN : b ^ N = b := by
    have he := pow_root_eq_jacobi hodd ((s : ℤ) - 2) (r := b) (by simpa using hb)
    simpa [hminus] using he

  let c := (a + b) / 2
  let d := (a - b) / 2
  have hcd : c * d = 1 := by
    dsimp [c, d]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero htwo htwo)]
    calc
      (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring
      _ = _ := by rw [ha, hb]; ring
  have hc : c ≠ 0 := left_ne_zero_of_mul_eq_one hcd
  have htrace : c ^ 2 + (c ^ 2)⁻¹ = (s : F) := by
    have hsum : c + d = a := by
      change (a + b) / 2 + (a - b) / 2 = a
      rw [← add_div, div_eq_iff htwo]
      ring
    rw [← inv_pow, inv_eq_of_mul_eq_one_right hcd]
    calc
      c ^ 2 + d ^ 2 = (c + d) ^ 2 - 2 * (c * d) := by ring
      _ = _ := by rw [hsum, hcd, ha]; ring
  have hcN : c ^ N = -d := by
    change frobenius F N ((a + b) / 2) = -((a - b) / 2)
    rw [map_div₀, map_add, map_ofNat, frobenius_def, frobenius_def, haN, hbN]
    ring
  have hnorm : c ^ (N + 1) = -1 := by rw [pow_succ, hcN, neg_mul, mul_comm, hcd]

  let y := (c ^ 2) ^ m
  have hy : y ^ 2 = -1 := by
    change ((c ^ 2) ^ m) ^ 2 = -1
    rw [← pow_mul, ← pow_mul, show 2 * (m * 2) = 4 * m by omega]
    rcases hshape with h | h
    · rwa [← h]
    · rw [← h, Nat.mul_comm 3, pow_mul, hnorm]
      norm_num
  have hinv : y⁻¹ = -y := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hy, neg_neg])
  apply (algebraMap (ZMod N) F).injective
  rw [map_zero, map_traceTest, map_natCast, ← htrace, traceTest_eq k (pow_ne_zero 2 hc)]
  change y + y⁻¹ = 0
  rw [hinv, add_neg_cancel]

private theorem four_mul_quarter {N k q : ℕ} (hN : N = q * 2 ^ k - 1)
    (hq : 0 < q) (hk : 2 ≤ k) : N + 1 = 4 * (q * 2 ^ (k - 2)) := by
  have hpow : 2 ^ k = 2 ^ (k - 2) * 4 := by
    rw [← Nat.sub_add_cancel hk, pow_add]
    simp
  rw [hN, Nat.sub_add_cancel (Nat.mul_pos hq (Nat.two_pow_pos k)), hpow]
  ring

/-- A prime of the form `9 * 2^k - 1` passes the trace test for any admissible seed. -/
theorem zero_of_prime {N k s : ℕ} (hp : N.Prime) (hN : N = 9 * 2 ^ k - 1)
    (hk : 2 ≤ k) (hplus : jacobiSym ((s : ℤ) + 2) N = -1)
    (hminus : jacobiSym ((s : ℤ) - 2) N = 1) : traceTest k (s : ZMod N) = 0 :=
  zero_of_prime_shape hp (Or.inl (four_mul_quarter hN (by decide) hk)) hplus hminus

/-- A prime of the form `3 * 2^k - 1` passes the same trace test for any admissible seed. -/
theorem zero_of_prime_three {N k s : ℕ} (hp : N.Prime) (hN : N = 3 * 2 ^ k - 1)
    (hk : 2 ≤ k) (hplus : jacobiSym ((s : ℤ) + 2) N = -1)
    (hminus : jacobiSym ((s : ℤ) - 2) N = 1) : traceTest k (s : ZMod N) = 0 := by
  apply zero_of_prime_shape hp (Or.inr ?_) hplus hminus
  rw [four_mul_quarter hN (by decide) hk]
  ring

end ThabitLucas

/- Quadratic characters for the deterministic Lucas seed `4 * 2^n + 2`. -/
namespace ThabitLucas
open scoped NumberTheorySymbols

def third (n : ℕ) := 9 * 2^(2*n-1)-1
def seed (n : ℕ) := 4 * 2^n+2

private theorem third_double {n : ℕ} (hn : 0<n) : 2*(third n)+2=9*((2:ℕ)^n)^2 := by
  have eq : (2:ℕ)^(2*n-1)*2=(2^n)^2 := by
    rw [← pow_succ, ← pow_mul, show 2*n-1+1=n*2 by omega]
  unfold third
  have h := Nat.two_pow_pos (2*n-1)
  omega

private theorem exponent_mod_seven (n : ℕ) : (2:ℕ)^n ≡ 2^(n%3) [MOD 7] := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using
    (((by decide : (2:ℕ)^3 ≡ 1 [MOD 7]).pow (n/3)).mul_left (2^(n%3)))

private theorem jacobi_congr_nat {x y m : ℕ} (h : x ≡ y [MOD m]) : J((x:ℤ) | m)=J((y:ℤ) | m) := by
  apply jacobiSym.mod_left'
  exact_mod_cast (show x%m=y%m from h)

/-- A multiple of three yields the factor seven. -/
theorem seven_dvd {n : ℕ} (hn : 0<n) (h : n%3=0) : 7 ∣ third n := by
  have ha := exponent_mod_seven n
  rw [h,pow_zero] at ha
  have hb := (ha.pow 2).mul_left 9
  rw [← third_double hn] at hb
  change (2*third n+2)%7=(9*1^2)%7 at hb
  omega

/-- For a viable exponent the two Lucas input characters have opposite signs. -/
theorem seed_characters {n : ℕ} (hn : 7<n) (h : n%3 ≠ 0) :
    J((seed n:ℤ)+2 | third n) = -1 ∧ J((seed n:ℤ)-2 | third n) = 1 := by
  let a : ℕ := 2^n
  let A := a+1
  let R := third n
  have hR : 2*R+2=9*a^2 := third_double (by omega)
  have ha : 8 ∣ a := by dsimp [a]; exact Nat.pow_dvd_pow 2 (by omega : 3≤n)
  have hA8 : A%8=1 := by dsimp [A]; omega
  have hR8 : R%8=7 := by
    have ht : 8 ∣ (2:ℕ)^(2*n-1) := Nat.pow_dvd_pow 2 (by omega : 3 ≤ 2*n-1)
    dsimp [R,third]; have := Nat.two_pow_pos (2*n-1); omega
  have hAO : Odd A := Nat.odd_iff.mpr (by omega)
  have hRO : Odd R := Nat.odd_iff.mpr (by omega)
  have h2A : J(2 | A) = 1 := by rw [jacobiSym.mod_right 2 hAO]; change J(2 | A%8)=1; rw [hA8]; norm_num
  have h2R : J(2 | R) = 1 := by rw [jacobiSym.mod_right 2 hRO]; change J(2 | R%8)=1; rw [hR8]; norm_num
  have ha1 : 1≤a := Nat.two_pow_pos n
  have hseven : 2*R ≡ 7 [MOD A] := by
    have hR7 : 7 ≤ 2*R := by omega
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hR7).2
    refine ⟨9*(a-1), ?_⟩
    have hs : 2*R-7+7=2*R := by omega
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    change 2*R-7=(a+1)*(9*(a-1))
    rw [hb] at hR ⊢
    simp only [Nat.add_one_sub_one]
    nlinarith only [hR,hs]
  have hA7 : A%7=3 ∨ A%7=5 := by
    have ht := exponent_mod_seven n
    change a%7=2^(n%3)%7 at ht
    have hn3 : n%3=1 ∨ n%3=2 := by omega
    rcases hn3 with hj|hj <;> rw [hj] at ht <;> dsimp [A] <;> omega
  have h7 : J((A:ℤ) | 7) = -1 := by
    rcases hA7 with hh|hh
    · rw [jacobi_congr_nat (show A ≡ 3 [MOD 7] from hh)]; norm_num
    · rw [jacobi_congr_nat (show A ≡ 5 [MOD 7] from hh)]; norm_num
  have hAR : J((A:ℤ) | R) = -1 := by
    calc J((A:ℤ) | R) = J((R:ℤ) | A) := jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hRO
         _ = J(((2*R:ℕ):ℤ) | A) := by push_cast; rw [jacobiSym.mul_left,h2A,one_mul]
         _ = J(7 | A) := jacobi_congr_nat hseven
         _ = J((A:ℤ) | 7) := (jacobiSym.quadratic_reciprocity_one_mod_four (a:=A) (b:=7) (by omega) (by decide)).symm
         _ = -1 := h7
  have h4 : J(4 | R) = 1 := by rw [show (4:ℤ)=2*2 by decide, jacobiSym.mul_left,h2R]; decide
  have hs : (seed n:ℤ)=4*(a:ℤ)+2 := by simp [seed,a]
  constructor
  · rw [hs, show 4*(a:ℤ)+2+2=4*(A:ℤ) by dsimp [A]; ring]
    change J(4*(A:ℤ) | R) = -1
    rw [jacobiSym.mul_left,h4,hAR]; decide
  · rw [hs,add_sub_cancel_right]
    change J(4*((2:ℤ)^n) | R) = 1
    rw [jacobiSym.mul_left,h4,jacobiSym.pow_left,h2R,one_pow,one_mul]

end ThabitLucas

/- A deterministic Lucas seed for the first-kind Thabit number `3 * 2^e - 1`. -/

namespace ThabitLucas

open ThabitNumber
open scoped NumberTheorySymbols

private def firstSeedExponent (e : ℕ) : ℕ :=
  if e % 4 = 0 then 2 else if e % 8 = 2 then 4 else (e - 1).divMaxPow 3

/-- Use `U = 4` for `e ≡ 0 (mod 4)`, `U = 16` for `e ≡ 2 (mod 8)`, and otherwise
`U = 2^m`, where `m` is `e - 1` with all factors of three removed. -/
def firstSeed (e : ℕ) : ℕ := 4 * 2 ^ firstSeedExponent e + 2

private theorem pow_mod_period {b d q : ℕ} (h : b^d ≡ 1 [MOD q]) (n : ℕ) :
    b^n ≡ b^(n % d) [MOD q] := by
  conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (h.pow (n / d)).mul_left (b^(n % d))

private theorem first_cast (e : ℕ) : (thabitNumber e : ℤ) = 3 * (2 : ℤ)^e - 1 := by
  have h := Nat.two_pow_pos e
  simp [thabitNumber, Nat.cast_sub (show 1 ≤ 3 * 2^e by omega)]

/-- Reciprocity for the two fixed choices `U + 1 = 5, 17`. -/
private theorem first_period_character {e d q : ℕ} (hq : q % 4 = 1) (hK : Odd (thabitNumber e))
    (h : (2 : ℕ)^d ≡ 1 [MOD q]) :
    J((q : ℤ) | thabitNumber e) = J(3 * (2 : ℤ)^(e % d) - 1 | q) := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hq hK]
  apply jacobiSym.mod_left'
  have hp := Int.natCast_modEq_iff.mpr (pow_mod_period h e)
  push_cast at hp
  rw [first_cast]
  exact (hp.mul_left 3).sub_right 1

/-- A pure power `e - 1 = 3^j` is already covered by one of the fixed choices. -/
private theorem pure_power_cases {e j : ℕ} (he : e = 3^j + 1) : e % 4 = 0 ∨ e % 8 = 2 := by
  have hp : 3^j % 8 = 3^(j % 2) % 8 := pow_mod_period (by decide) j
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj <;>
    rw [hj] at hp <;> norm_num at hp <;> omega

/-- For `A = 2^m + 1` the odd exponent `3^j` gives `K ≡ -7 (mod A)`.
The residues `A ≡ 3, 5 (mod 7)` both have Jacobi symbol `-1`. -/
private theorem stripped_character {e m j : ℕ} (hm : 2 ≤ m) (hm3 : ¬ 3 ∣ m)
    (he : e = m * 3^j + 1) (hK : Odd (thabitNumber e)) :
    J(((2^m + 1 : ℕ) : ℤ) | thabitNumber e) = -1 := by
  let U : ℕ := 2^m
  let A := U + 1
  have hU4 : 4 ∣ U := Nat.pow_dvd_pow 2 hm
  have hA4 : A % 4 = 1 := by dsimp [A]; omega
  have hAO : Odd A := Nat.odd_iff.mpr (by omega)
  have hU : (U : ℤ) ≡ -1 [ZMOD (A : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    simp [A, sub_eq_add_neg]
  have hK7 : (thabitNumber e : ℤ) ≡ -7 [ZMOD (A : ℤ)] := by
    have ho : Odd ((3 : ℕ)^j) := (by decide : Odd (3 : ℕ)).pow
    have hp := ((hU.pow (3^j)).mul_left 6).sub_right 1
    rw [ho.neg_one_pow] at hp
    rw [first_cast, he, pow_succ, pow_mul]
    convert hp using 1 <;> push_cast [U]
    ring
  have hA7 : A % 7 = 3 ∨ A % 7 = 5 := by
    have hp : 2^m % 7 = 2^(m % 3) % 7 := pow_mod_period (by decide) m
    rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h <;>
      rw [h] at hp <;> dsimp [A, U] <;> omega
  have h7 : J((A : ℤ) | 7) = -1 := by
    calc
      J((A : ℤ) | 7) = J(((A % 7 : ℕ) : ℤ) | 7) := by
        simpa only [Int.natCast_mod, Nat.cast_ofNat] using jacobiSym.mod_left (A : ℤ) 7
      _ = -1 := by rcases hA7 with h | h <;> rw [h] <;> norm_num
  have hsign : J(-1 | A) = 1 := by
    rw [jacobiSym.mod_right (-1) hAO]
    change J(-1 | A % 4) = 1
    rw [hA4]; norm_num
  calc
    J((A : ℤ) | thabitNumber e) = J((thabitNumber e : ℤ) | A) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hA4 hK
    _ = J(-7 | A) := jacobiSym.mod_left' hK7
    _ = J(7 | A) := by rw [show (-7 : ℤ) = -1 * 7 by decide, jacobiSym.mul_left, hsign, one_mul]
    _ = J((A : ℤ) | 7) := (jacobiSym.quadratic_reciprocity_one_mod_four hA4 (by decide)).symm
    _ = -1 := h7

/-- For every `e ≥ 7`, the deterministic seed has the two required Jacobi characters. -/
theorem first_seed_characters {e : ℕ} (he : 7 ≤ e) :
    J((firstSeed e : ℤ) + 2 | thabitNumber e) = -1 ∧
    J((firstSeed e : ℤ) - 2 | thabitNumber e) = 1 := by
  have hK8 : thabitNumber e % 8 = 7 := by
    have h8 : 8 ∣ (2 : ℕ)^e := Nat.pow_dvd_pow 2 (by omega : 3 ≤ e)
    have := Nat.two_pow_pos e
    unfold thabitNumber
    omega
  have hK : Odd (thabitNumber e) := Nat.odd_iff.mpr (by omega)
  have h2 : J(2 | thabitNumber e) = 1 := by
    rw [jacobiSym.mod_right 2 hK]
    change J(2 | thabitNumber e % 8) = 1
    rw [hK8]; norm_num
  have hA : J(((2^(firstSeedExponent e) + 1 : ℕ) : ℤ) | thabitNumber e) = -1 := by
    unfold firstSeedExponent
    split_ifs with h4 h8
    · exact (first_period_character (q := 5) (d := 4) (by decide) hK (by decide)).trans (by norm_num [h4])
    · exact (first_period_character (q := 17) (d := 8) (by decide) hK (by decide)).trans (by norm_num [h8])
    · let m := (e - 1).divMaxPow 3
      let j := padicValNat 3 (e - 1)
      have hfac : m * 3^j = e - 1 := Nat.divMaxPow_mul_pow_padicValNat 3 (e - 1)
      have hm3 : ¬ 3 ∣ m := Nat.not_dvd_divMaxPow (by decide) (by omega)
      have hm1 : m ≠ 1 := by
        intro h
        rw [h, one_mul] at hfac
        exact (pure_power_cases (e := e) (j := j) (by omega)).elim h4 h8
      have hm0 : m ≠ 0 := fun h => hm3 (h ▸ dvd_zero 3)
      have heq : e = m * 3^j + 1 := by rw [hfac]; omega
      exact stripped_character (by omega : 2 ≤ m) hm3 heq hK
  have h4 := jacobiSym.at_four hK
  let t := firstSeedExponent e
  have hs : (firstSeed e : ℤ) = 4 * (2 : ℤ)^t + 2 := by simp [firstSeed, t]
  push_cast at hA
  constructor
  · rw [hs, show 4 * (2 : ℤ)^t + 2 + 2 = 4 * (2^t + 1) by ring, jacobiSym.mul_left, h4, hA]
    decide
  · rw [hs, add_sub_cancel_right, jacobiSym.mul_left, h4, jacobiSym.pow_left, h2, one_pow, one_mul]

end ThabitLucas

/- A deterministic Lucas–Lehmer–Riesel test specialized to Thābit's third number. -/
namespace ThabitLucas

/-- The exponent gives a known power of two larger than any possible least factor. -/
theorem lucas_shape_bounds {k h N : ℕ} (hk : 4≤k) (hh : 1≤h) (h9 : h≤9)
    (hN : N=h*2^k-1) : 2<N ∧ Odd N ∧ N<(2^k-1)^2 := by
  have hx : 16≤(2:ℕ)^k := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have hlow : 2^k ≤ h*2^k := by simpa using Nat.mul_le_mul_right (2^k) hh
  have hu := Nat.mul_le_mul_right (2^k) h9
  have pos := Nat.two_pow_pos (k-1)
  have heven : (2:ℕ)^k = 2^(k-1)*2 := by conv_lhs => rw [show k=k-1+1 by omega, pow_succ]
  refine ⟨by omega, ⟨h*2^(k-1)-1, ?_⟩, ?_⟩
  · rw [heven, ← Nat.mul_assoc] at hN
    have := Nat.mul_pos (by omega : 0<h) pos
    omega
  · let t := (2:ℕ)^k-1
    have ht : 15≤t := by dsimp [t]; omega
    have ht' : t+1=2^k := by dsimp [t]; omega
    change N<t^2
    nlinarith only [hu, hN,ht',ht, show h*2^k-1+1=h*2^k by omega,
      Nat.mul_le_mul_right t ht]

/-- A prime third member forces `n % 3 ≠ 0`, and otherwise its primality is exactly one zero residue. -/
theorem third_prime_iff {n : ℕ} (hn : 7<n) : (third n).Prime ↔
    n%3≠0 ∧ traceTest (2*n-1) (seed n : ZMod (third n))=0 := by
  have hk : 4≤2*n-1 := by omega
  obtain ⟨hl,ho,hb⟩ := lucas_shape_bounds hk (by decide : 1≤9) (by decide : 9≤9) (N:=third n) rfl
  constructor
  · intro hp
    have hR7 : 7<third n := by
      have hx : 16 ≤ (2:ℕ)^(2*n-1) := Nat.pow_le_pow_right (n:=2) (by decide) hk
      unfold third; omega
    have h3 : n%3≠0 := fun h =>
      Nat.not_prime_of_dvd_of_lt (seven_dvd (by omega) h) (by decide) hR7 hp
    obtain ⟨hplus,hminus⟩ := seed_characters hn h3
    exact ⟨h3,zero_of_prime hp rfl (by omega) hplus hminus⟩
  · rintro ⟨_,ht⟩
    exact prime_of_zero hl ho (by omega) hb ht

end ThabitLucas

/- Simultaneous Lucas traces for the exact upstream primality conditions. -/

namespace ThabitLucas
open ThabitNumber (thabitNumber)

/-- At an exponent at least seven the Thābit number is prime precisely when the
explicitly seeded Lucas sequence reaches zero. -/
theorem first_prime_iff {e : ℕ} (he : 7≤e) :
    (thabitNumber e).Prime ↔ traceTest e (firstSeed e : ZMod (thabitNumber e))=0 := by
  obtain ⟨hl,ho,hb⟩ := lucas_shape_bounds (by omega : 4≤e) (by decide : 1≤3)
    (by decide : 3≤9) (N:=thabitNumber e) rfl
  obtain ⟨hplus,hminus⟩ := first_seed_characters he
  exact ⟨fun hp => zero_of_prime_three hp rfl (by omega) hplus hminus,
         prime_of_zero hl ho (by omega) hb⟩

/-- All quantities on the right are fixed by the exponent alone. -/
def passesAll (n : ℕ) : Prop := n%3≠0 ∧
  traceTest (n-1) (firstSeed (n-1) : ZMod (thabitNumber (n-1)))=0 ∧
  traceTest n (firstSeed n : ZMod (thabitNumber n))=0 ∧
  traceTest (2*n-1) (seed n : ZMod (third n))=0

theorem triple_iff {n : ℕ} (hn : 7<n) :
    ((thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (9*2^(2*n-1)-1).Prime) ↔
    passesAll n := by
  change ((thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧ (third n).Prime) ↔ _
  rw [first_prime_iff (by omega : 7≤n-1), first_prime_iff (by omega : 7≤n), third_prime_iff hn]
  unfold passesAll
  exact ⟨fun ⟨hp,hq,h3,hr⟩ => ⟨h3,hp,hq,hr⟩, fun ⟨h3,hp,hq,hr⟩ => ⟨hp,hq,h3,hr⟩⟩

/-- The upstream existence problem is equivalent to a simultaneous zero of three
explicit Lucas traces at an eligible exponent. -/
theorem exists_thabit_amicable_exponent_gt_seven_iff_lucas :
    (∃ n > 7, (thabitNumber (n-1)).Prime ∧ (thabitNumber n).Prime ∧
        (9*2^(2*n-1)-1).Prime) ↔ ∃ n > 7, passesAll n := by
  exact exists_congr fun n => and_congr_right fun hn => triple_iff hn

end ThabitLucas

#print axioms ThabitLucas.exists_thabit_amicable_exponent_gt_seven_iff_lucas
