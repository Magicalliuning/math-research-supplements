import Density
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

namespace DenseSquare

/-- Directly read the shifted word, in the orientation of OMA R2.H1.R1.H2. -/
theorem shifted {w : List ℕ} (hb : ∀ d ∈ w, d ≤ 1) :
    Nat.ofDigits 3 (w.map (· + 1)) < 3^w.length ∧
    wt w.length (Nat.ofDigits 3 (w.map (· + 1))) = w.length := by
  induction w with
  | nil => simp
  | cons d w ih =>
    have hd := hb d (by simp)
    obtain ⟨hl, hw⟩ := ih (fun e he => hb e (by simp [he]))
    rw [List.length_cons,List.map_cons,Nat.ofDigits_cons]
    change d+1+3*Nat.ofDigits 3 (w.map (· + 1)) < _ ∧ _
    have h := cat (k:=1) (x:=d+1) (by omega) hl
    rw [pow_one,add_comm 1 w.length] at h
    have hd' : wt 1 (d+1) = 1 := by rw [wt, if_neg (by omega),wt]
    rw [hd',hw] at h
    exact ⟨h.1,h.2.trans (by omega)⟩

theorem long_word {w : List ℕ} {y : ℕ} (hb : ∀ d ∈ w, d ≤ 1)
    (hy : Nat.ofDigits 3 (w.map (· + 1)) = y^2) :
    4*demand w.length*(support w.length y + 1)^2 + demand w.length ^ 2 ≤
      ((support w.length y + 1)^2)^2 ∧
    18*w.length ≤ 17*(support w.length y + 1)^2 + 234 := by
  have h := shifted hb
  rw [hy] at h
  exact dense h.1 h.2

/-- The arithmetic version only needs the shift identity. -/
theorem transport {L X Y : ℕ} (hs : 2*Y+1 = 2*X + 3^L)
    (hd : ∀ i < L, X / 3^i % 3 ≤ 1) : wt L Y = L := by
  induction L generalizing X Y with
  | zero => rfl
  | succ L ih =>
    have h := hd 0 (by omega)
    rw [pow_zero, Nat.div_one] at h
    rw [pow_succ] at hs
    have ht : 2*(Y/3)+1 = 2*(X/3)+3^L := by omega
    rw [wt,if_neg (by omega),ih ht (by
      intro i hi
      rw [Nat.div_div_eq_div_mul,← pow_succ']
      exact hd _ (by omega))]
    omega

/-- Failure of the profile forces a first *interior* 2 in the original square.
The bottom and top arguments adapt HalfRuns.window_first. -/
theorem first {L x y : ℕ} (hs : 2*y^2+1 = 2*x^2+3^L) (hx : 2*x^2 < 3^L)
    (h : ((support L y + 1)^2)^2 < 4*demand L*(support L y + 1)^2 + demand L^2 ∨
      17*(support L y + 1)^2 + 234 < 18*L) :
    ∃ i, 2 ≤ i ∧ i+1 < L ∧ x^2 / 3^i % 3 = 2 ∧ ∀ j < i, x^2 / 3^j % 3 ≤ 1 := by
  classical
  have hbad : ∃ i < L, x^2 / 3^i % 3 > 1 := by
    by_contra! hn
    have hi := dense (by omega : y^2 < 3^L) (transport hs hn)
    omega
  let i := Nat.find hbad
  have hi : i < L ∧ x^2 / 3^i % 3 > 1 := Nat.find_spec hbad
  have h3 : 3 ∣ 3^L := dvd_pow_self _ (by omega)
  have sq (z : ℕ) : z^2%3=0 ∨ z^2%3=1 := by
    have := Nat.mod_lt z (by decide : 0 < 3)
    rw [Nat.pow_mod]
    interval_cases z % 3 <;> decide
  have h0 := sq x
  have h1 := sq y
  have h9 : 9 ∣ x^2 := pow_dvd_pow_of_dvd
    (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero (by omega : x^2%3=0))) 2
  have he : x^2 / 3^i % 3 = 2 := by omega
  have hlo : 2 ≤ i := by
    by_contra! hn
    interval_cases i <;> norm_num at he <;> omega
  have hhi : i+1 < L := by
    by_contra! hn
    rw [show L = i+1 by omega, pow_succ (3:ℕ) i] at hx
    have hdiv := Nat.mod_add_div (x^2) (3^i)
    have htwo : 2 ≤ x^2 / 3^i := he.symm.le.trans (Nat.mod_le _ _)
    have hmul := Nat.mul_le_mul_left (3^i) htwo
    omega
  refine ⟨i,hlo,hhi,he,?_⟩
  intro j hj
  have hn := Nat.find_min hbad (show j < Nat.find hbad from hj)
  omega

end DenseSquare
