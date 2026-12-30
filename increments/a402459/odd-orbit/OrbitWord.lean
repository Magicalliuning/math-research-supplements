import OrbitCarry
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

namespace OddOrbit

theorem read {w : List ℕ} (hb : ∀ d ∈ w, d≤1) :
    (∀ i<w.length, Nat.ofDigits 3 w / 3^i % 3 ≤ 1) ∧
    2*Nat.ofDigits 3 (w.map (·+1))+1=2*Nat.ofDigits 3 w + 3^w.length := by
  induction w with
  | nil => simp [Nat.ofDigits]
  | cons d w ih =>
    obtain ⟨hd,he⟩ := ih (fun e h => hb e (by simp [h]))
    have h0 := hb d (by simp)
    rw [List.length_cons,List.map_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
    constructor
    · intro i hi
      cases i with
      | zero =>
        simp only [pow_zero,Nat.div_one]
        omega
      | succ i =>
        rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
          Nat.div_eq_of_lt (by omega : d<3),zero_add]
        exact hd i (by omega)
    · omega

theorem word {D t r k : ℕ} {w : List ℕ} {y : ℕ}
    (hd : D%2=1) (ht : D ∣ 3^t+1) (hr : D≤2*3^r)
    (hk : k+(r+t+t)≤w.length)
    (hb : ∀ d ∈ w, d≤1) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2) :
    3^k+2*D^2*(Nat.ofDigits 3 w%3^k) ≤
      2*((D*y)^2%3^(k+(r+t+t)))+D^2 := by
  obtain ⟨h1,h2⟩ := read hb
  rw [hy] at h2
  rw [mul_pow]
  exact shifted_bound hd ht hr hk h2 (fun i h => h1 i (by omega))

/-- The endpoints follow the author's HalfRuns.window_first argument. -/
theorem first {D t r k x y L : ℕ} (hd : D%2=1) (ht : D ∣ 3^t+1) (hr : D≤2*3^r)
    (hl : k+(r+t+t)≤L) (he : 2*y^2+1=2*x^2+3^L) (hx : 2*x^2<3^L)
    (h : 2*((D*y)^2%3^(k+(r+t+t)))+D^2 < 3^k+2*D^2*(x^2%3^k)) :
    ∃ i, 2≤i ∧ i<k+(r+t+t) ∧ i+1<L ∧ x^2/3^i%3=2 ∧ ∀ j<i, x^2/3^j%3≤1 := by
  classical
  have bad : ∃ i < k+(r+t+t), x^2/3^i%3>1 := by
    by_contra! hh
    rw [mul_pow] at h
    exact (shifted_bound hd ht hr hl he hh).not_gt h
  let i := Nat.find bad
  have hi : i<k+(r+t+t) ∧ x^2/3^i%3>1 := Nat.find_spec bad
  have h3 : 3 ∣ 3^L := dvd_pow_self _ (by omega)
  have sq (z : ℕ) : z^2%3=0 ∨ z^2%3=1 := by
    have := Nat.mod_lt z (by decide : 0<3)
    rw [Nat.pow_mod]
    interval_cases z%3 <;> decide
  have h0 := sq x
  have h1 := sq y
  have h9 : 9 ∣ x^2 := pow_dvd_pow_of_dvd
    (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero (by omega : x^2%3=0))) 2
  have hh : x^2/3^i%3=2 := by omega
  have hlo : 2≤i := by
    by_contra! hn
    interval_cases i <;> norm_num at hh <;> omega
  have hhi : i+1<L := by
    by_contra! hn
    rw [show L=i+1 by omega,pow_succ (3:ℕ) i] at hx
    have hdiv := Nat.mod_add_div (x^2) (3^i)
    have hmul := Nat.mul_le_mul_left (3^i) (hh.symm.le.trans (Nat.mod_le _ _))
    omega
  refine ⟨i,hlo,hi.1,hhi,hh,?_⟩
  intro j hj
  have := Nat.find_min bad (show j<Nat.find bad from hj)
  omega

end OddOrbit
