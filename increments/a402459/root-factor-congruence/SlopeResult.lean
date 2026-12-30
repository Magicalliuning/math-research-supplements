import SlopeWord

namespace TwoPowers

theorem first {L x y t u : ℕ} {ε : ℤ}
    (hs : 2*y^2+1=2*x^2+3^L) (hl : 3^L ≤ 3*x^2) (hx : 2*x^2<3^L)
    (he : ε=1 ∨ ε= -1) (ht : 0<t) (hu : t<u)
    (hf : (3:ℤ)^L ∣ form t u x y ε) :
    ∃ i, 2≤i ∧ i+1<L ∧ x^2/3^i%3=2 ∧ ∀ j<i, x^2/3^j%3≤1 := by
  classical
  have bad : ∃ i<L, x^2/3^i%3>1 := by
    by_contra! hh
    refine no_form (L:=L) (x:=x) (y:=y) ⟨hs,hl,hx,?_⟩ he ht hu hf
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have hv := Nat.mod_add_div (x^2%(3^k*3)) (3^k)
      rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hv
      have := Nat.mul_le_mul_left (3^k) (hh k hk)
      have := ih (by omega)
      rw [pow_succ (3:ℕ) k]
      omega
  let i := Nat.find bad
  have hi : i<L ∧ x^2/3^i%3>1 := Nat.find_spec bad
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
  refine ⟨i,hlo,hhi,hh,?_⟩
  intro j hj
  have := Nat.find_min bad (show j < Nat.find bad from hj)
  omega

theorem factors {L x y t u : ℕ} {ε : ℤ} (h : Window L x y)
    (he : ε=1 ∨ ε= -1) (ht : 0<t) (hu : t<u) :
    ¬ (1+(3:ℤ)^u)*(y+ε*x) ≡ (1+(3:ℤ)^t)*(y-ε*x) [ZMOD (3:ℤ)^L] := by
  intro h0
  exact no_form h he ht hu (by
    have h1 := Int.modEq_iff_dvd.mp (show (1+(3:ℤ)^t)*(y-ε*x) ≡
      (1+(3:ℤ)^u)*(y+ε*x) [ZMOD (3:ℤ)^L] from h0.symm)
    unfold form
    obtain ⟨a,ha⟩ := h1
    exact ⟨a, by linarith only [ha]⟩)

end TwoPowers
