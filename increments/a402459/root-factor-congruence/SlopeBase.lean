import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Two powers of three in a rational approximation to the ratio of the root factors.
Liuning Peng (@Magicalliuning), with OpenAI Codex. -/
namespace TwoPowers

def test (T W X : ℤ) : ℤ :=
  8*(1+T)*(1+T*W)*X + T^2*(W-1)^2

def legal (L X : ℕ) := ∀ i≤L, 2*(X%3^i)<3^i

theorem parity (n : ℕ) :
    (n%2=0 ∧ (3:ℤ)^n%8=1) ∨ (n%2=1 ∧ (3:ℤ)^n%8=3) := by
  induction n with
  | zero => left;decide
  | succ n ih => rw [pow_succ]; omega

theorem factor {n m : ℕ} (h : n<m) : ∃ a : ℤ, (3:ℤ)^m=3*3^n*a := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1≤m by omega)
  exact ⟨3^k,by rw [hk,pow_add,pow_succ']⟩

theorem cancel3 {n a x y : ℕ} (ha : ¬3 ∣ a)
    (h : (3:ℤ)^n ∣ (a:ℤ)*((x:ℤ)-y)) : x ≡ y [MOD 3^n] := by
  have hc : Nat.Coprime 3 a := Nat.prime_three.coprime_iff_not_dvd.mpr ha
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left n)
  rw [Nat.modEq_iff_dvd]
  push_cast
  obtain ⟨z,hz⟩ := h
  exact ⟨-z,by linarith only [hz]⟩

theorem read_test {t w k X : ℕ} (ht : 0<t) {C : ℤ} (hc : 8 ∣ C)
    (h0 : 0≤C) (hu : C<8*(3:ℤ)^k)
    (he : (3:ℤ)^k ∣ (1+3^t)*(1+3^t*3^w)*C+(3^w-1)^2)
    (hh : (3:ℤ)^(2*t+k) ∣ test (3^t) (3^w) X) :
    8*((X%3^(2*t+k):ℕ):ℤ) = ((3:ℤ)^t)^2*C := by
  obtain ⟨c,hc⟩ := hc
  have hp : 0≤c := by omega
  lift c to ℕ using hp
  have hcn : c<3^k := by exact_mod_cast (show (c:ℤ)<3^k by omega)
  let a := 8*(1+3^t)*(1+3^t*3^w)
  have ha : ¬ 3 ∣ a := by
    have hd : 3 ∣ (3:ℕ)^t := dvd_pow_self _ ht.ne'
    have hd' := dvd_mul_of_dvd_left hd (3^w)
    unfold a
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h|h
    · rcases Nat.prime_three.dvd_mul.mp h with h|h <;> omega
    · omega
  have hpow : (3:ℤ)^(2*t+k) = ((3:ℤ)^t)^2 * 3^k := by
    rw [pow_add,mul_comm 2 t,pow_mul]
  have hn : X ≡ (3^t)^2*c [MOD 3^(2*t+k)] := by
    apply cancel3 ha
    obtain ⟨s,hs⟩ := he
    obtain ⟨z,hz⟩ := hh
    rw [hc] at hs
    rw [hpow] at hz ⊢
    refine ⟨z-s,?_⟩
    unfold test at hz
    unfold a
    push_cast
    linear_combination hz - ((3:ℤ)^t)^2 * hs
  have hl : (3^t)^2*c < 3^(2*t+k) := by
    rw [pow_add,mul_comm 2 t,pow_mul]
    exact Nat.mul_lt_mul_of_pos_left hcn (by positivity)
  unfold Nat.ModEq at hn
  rw [Nat.mod_eq_of_lt hl] at hn
  rw [hn,hc]
  push_cast
  ring

theorem forbid {t w k X : ℕ} (ht : 0<t) {C : ℤ} (hc : 8 ∣ C)
    (h0 : 4*(3:ℤ)^k ≤ C) (hu : C<8*(3:ℤ)^k)
    (he : (3:ℤ)^k ∣ (1+3^t)*(1+3^t*3^w)*C+(3^w-1)^2)
    (hh : (3:ℤ)^(2*t+k) ∣ test (3^t) (3^w) X)
    (h : 2*(X%3^(2*t+k))<3^(2*t+k)) : False := by
  have ha := read_test ht hc (le_trans (by positivity) h0) hu he hh
  have hb : 2*((X%3^(2*t+k):ℕ):ℤ)<(3:ℤ)^(2*t+k) := by exact_mod_cast h
  rw [show (3:ℤ)^(2*t+k)=((3:ℤ)^t)^2*3^k by rw [pow_add,mul_comm 2 t,pow_mul]] at hb
  linarith only [ha,hb,mul_le_mul_of_nonneg_left h0 (sq_nonneg ((3:ℤ)^t))]

end TwoPowers
