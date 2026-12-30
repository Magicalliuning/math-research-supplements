import SlopeBase
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.Basic

namespace TwoPowers

/-- An elementary Pell step, following the author's earlier ReturnCut argument. -/
theorem eight_square {n z : ℕ} (hn : 0<n) (hz : 8*z^2+1=3^n) : z=1 := by
  have even : n%2=0 := by
    have he : 8*(z:ℤ)^2+1=3^n := by exact_mod_cast hz
    rcases parity n with h|h <;> omega
  let H := 3^(n/2)
  have he : H^2 = 8*z^2+1 := by
    unfold H
    rw [←pow_mul, show n/2*2=n by omega,hz]
  have h3 : 3∣H := dvd_pow_self _ (by omega)
  have hodd : Odd H := by
    have h : Odd (H^2) := ⟨4*z^2,by omega⟩
    exact (Nat.odd_pow_iff (by decide : 2≠0)).mp h
  obtain ⟨a,ha⟩ := hodd
  have hg : Nat.Coprime a (a+1) := Nat.coprime_self_add_right.mpr (by simp)
  have hmul : 2*a*(a+1)=(2*z)^2 := by rw [ha] at he;linarith
  have hq : ∃ b : ℕ, H+1=b^2 := by
    rcases Nat.even_or_odd a with h|h
    · have h1 : Nat.Coprime (2*a) (a+1) :=
        (Nat.coprime_two_left.mpr (by obtain ⟨k,hk⟩ := h;exact ⟨k,by omega⟩)).mul_left hg
      obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow
        (show IsUnit (gcd (2*a) (a+1)) from Nat.isUnit_iff.mpr h1) hmul
      have hsq : b^2%3=0 ∨ b^2%3=1 := by
        have := Nat.mod_lt b (by decide : 0<3)
        rw [Nat.pow_mod]
        interval_cases b%3 <;> decide
      omega
    · have h1 := (Nat.coprime_two_left.mpr h).mul_left hg.symm
      obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow
        (show IsUnit (gcd (2*(a+1)) a) from Nat.isUnit_iff.mpr h1)
        (show 2*(a+1)*a=(2*z)^2 by linarith only [hmul])
      exact ⟨b,by omega⟩
  obtain ⟨b,hb⟩ := hq
  have hb1 : 1≤b := by nlinarith
  have hf : (b-1)*(b+1)=H := by
    rw [Nat.sub_mul,Nat.sub_eq_of_eq_add (show b*(b+1)=H+1*(b+1) by nlinarith)]
  have hu : b-1∣3^(n/2) := by change b-1∣H; rw [←hf]; exact dvd_mul_right _ _
  have hv : b+1∣3^(n/2) := by change b+1∣H; rw [←hf]; exact dvd_mul_left _ _
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hu
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
  have hj0 : j≠0 := by intro h;rw [h,pow_zero] at hj;omega
  have hi0 : i=0 := by
    by_contra h
    have h1 : 3∣b-1 := by rw [hi];exact dvd_pow_self 3 h
    have h2 : 3∣b+1 := by rw [hj];exact dvd_pow_self 3 hj0
    omega
  rw [hi0,pow_zero] at hi
  rw [show b=2 by omega] at hb
  rw [show H=3 by omega] at he
  nlinarith

theorem square_gap {t L x y : ℕ} (ht : 2*t<L)
    (he : 2*y^2+1=2*x^2+3^L) (hh : 8*x^2+(3^t)^2=3*3^L) (hd : 3^t∣x) : False := by
  obtain ⟨z,rfl⟩ := hd
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ht.le
  have hz : 8*z^2+1=3^(a+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3^t)^2)
    rw [ha,pow_add,mul_comm 2 t,pow_mul] at hh
    rw [pow_succ 3 a]
    linarith only [hh]
  have ho := eight_square (by omega : 0<a+1) hz
  rw [ho] at hz he
  have hc : a+1=2 := Nat.pow_right_injective (by decide : 2≤3) (by change 3^(a+1)=3^2; rw [←hz];decide)
  have hl : 3^L=3*(3^t)^2 := by rw [ha,show a=1 by omega,pow_succ,mul_comm 2 t,pow_mul,mul_comm]
  rw [hl,mul_one] at he
  have ht4 : (3^t)^2%8=1 := by
    rw [←pow_mul,mul_comm t,pow_mul,show (3:ℕ)^2=9 by decide,Nat.pow_mod]
    simp
  have hy : y^2%4=0 ∨ y^2%4=1 := by
    have := Nat.mod_lt y (by decide : 0<4)
    rw [Nat.pow_mod]
    interval_cases y%4 <;> decide
  omega

end TwoPowers
