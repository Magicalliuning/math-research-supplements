import EveryCarry
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

namespace PrefixSquare

/-- Transfer the integer shift to any available prefix. -/
theorem transfer {L n X Y : ℕ} (he : 2*Y+1=2*X+3^L) (hn : n≤L)
    (hh : ∀ i<n, X/3^i%3≤1) : Dense n Y := by
  induction n generalizing X Y L with
  | zero => simp [Dense]
  | succ n ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [pow_succ] at he
      have ha := hh 0 (by omega)
      rw [pow_zero,Nat.div_one] at ha
      have ht := ih (by omega : 2*(Y/3)+1=2*(X/3)+3^L) (by omega)
        (by intro i hi;rw [Nat.div_div_eq_div_mul,← pow_succ'];exact hh _ (by omega))
      intro i hi
      cases i with
      | zero => rw [pow_zero,Nat.div_one];omega
      | succ i =>
        rw [pow_succ',← Nat.div_div_eq_div_mul]
        exact ht i (by omega)

/-- The detected digit lies strictly inside the original word. -/
theorem first {L k x y u : ℕ} (h : 2*y^2+1=2*x^2+3^L) (hs : 2*x^2<3^L)
    (hk : 2*k≤L) (he : y^2 ≡ u^2 [MOD 3^(2*k)])
    (hb : ¬Bound k (ds k (2*u)) (ds (2*k) (2*u))) :
    ∃ i, 2≤i ∧ i+1<L ∧ i<2*k ∧ x^2/3^i%3=2 ∧ ∀ j<i, x^2/3^j%3≤1 := by
  classical
  have bad : ∃ i < 2*k, x^2/3^i%3>1 := by
    by_contra! hh
    exact hb (local_square le_rfl (transfer h hk hh) he)
  let i := Nat.find bad
  have hi : i<2*k ∧ x^2/3^i%3>1 := Nat.find_spec bad
  have hd : x^2/3^i%3=2 := by omega
  have h3 : 3 ∣ 3^L := dvd_pow_self _ (by omega)
  have sq (z : ℕ) : z^2%3=0 ∨ z^2%3=1 := by
    have := Nat.mod_lt z (by decide : 0 < 3)
    rw [Nat.pow_mod]
    interval_cases z % 3 <;> decide
  have h0 := sq x
  have h1 := sq y
  have h9 : 9 ∣ x^2 := pow_dvd_pow_of_dvd
    (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero (by omega : x^2%3=0))) 2
  have hlo : 2 ≤ i := by
    by_contra! hn
    interval_cases i <;> norm_num at hd <;> omega
  have hhi : i+1 < L := by
    by_contra! hn
    rw [show L = i+1 by omega, pow_succ (3:ℕ) i] at hs
    have hdiv := Nat.mod_add_div (x^2) (3^i)
    have htwo : 2 ≤ x^2 / 3^i := hd.symm.le.trans (Nat.mod_le _ _)
    have hmul := Nat.mul_le_mul_left (3^i) htwo
    omega
  refine ⟨i,hlo,hhi,hi.1,hd,?_⟩
  intro j hj
  have := Nat.find_min bad (show j < Nat.find bad from hj)
  omega

end PrefixSquare
