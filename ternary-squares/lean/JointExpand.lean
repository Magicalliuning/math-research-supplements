import TernaryWindow

namespace HalfRuns
namespace Joint

def minus (t X : ℕ) := (3^t-1)^2*X%3^(3*t)
def plus (t X : ℕ) := (3^t+1)^2*X%3^(3*t)
def score (t X : ℕ) := max (minus t X) (plus t X)

theorem three_mod (t : ℕ) : (3:ℕ)^(3*t)=(3^t)^3 := by rw [mul_comm 3 t,pow_mul]

theorem expand_m {T A B C M N : ℤ} (he : (T-1)^2*(A+T*B+T^2*C)=M+T^3*N) :
    ∃ p : ℤ, M=A+T*(B-2*A)+T^2*(A+C-2*B+T*p) := by
  refine ⟨B-2*C+T*C-N,?_⟩
  linear_combination -he

theorem expand_p {T A B C J M N : ℤ} (hj : 2*J+2*B+1=T)
    (he : (T+1)^2*(A+T*B+T^2*C)=M+T^3*N) :
    ∃ q : ℤ, M=A+T*(B+2*A)+T^2*((A+C-2*J+T*q)-1) := by
  refine ⟨B+2*C+T*C-N+1,?_⟩
  linear_combination -he + T^2*hj

theorem low_expand {t X A B C W : ℕ} (hw : X%3^(3*t)=A+3^t*B+(3^t)^2*C) :
    ∃ N : ℤ, (W:ℤ)^2*(A+(3:ℤ)^t*B+((3:ℤ)^t)^2*C)=
      ((W^2*X%3^(3*t):ℕ):ℤ)+((3:ℤ)^t)^3*N := by
  have h1 : X%3^(3*t) ≡ X [MOD 3^(3*t)] := Nat.mod_mod _ _
  have h2 : W^2*X%3^(3*t) ≡ W^2*X [MOD 3^(3*t)] := Nat.mod_mod _ _
  have he := h2.trans (h1.mul_left (W^2)).symm
  rw [hw,Nat.modEq_iff_dvd] at he
  obtain ⟨z,hz⟩ := he
  have ht : ((3^(3*t):ℕ):ℤ)=((3:ℤ)^t)^3 := by exact_mod_cast three_mod t
  rw [ht] at hz
  rw [Nat.cast_mul (W^2),Nat.cast_pow W,Nat.cast_add,Nat.cast_add,
    Nat.cast_mul (3^t),Nat.cast_mul ((3^t)^2),Nat.cast_pow (3^t),Nat.cast_pow 3,
    Nat.cast_ofNat] at hz
  exact ⟨z,by linear_combination hz⟩

theorem frame_values {t X A B C J : ℕ}
    (hw : X%3^(3*t)=A+3^t*B+(3^t)^2*C)
    (hj : 2*J+2*B+1=3^t) :
    (∃ p : ℤ, (minus t X:ℤ)=A+3^t*((B:ℤ)-2*A)+((3:ℤ)^t)^2*
      (A+(C:ℤ)-2*B+3^t*p)) ∧
    (∃ q : ℤ, (plus t X:ℤ)=A+3^t*((B:ℤ)+2*A)+((3:ℤ)^t)^2*
      ((A+(C:ℤ)-2*J+3^t*q)-1)) := by
  have h0 : 1≤3^t := Nat.succ_le_of_lt (by positivity)
  obtain ⟨p,hp⟩ := low_expand (W:=3^t-1) hw
  obtain ⟨q,hq⟩ := low_expand (W:=3^t+1) hw
  rw [Nat.cast_sub h0,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hq
  exact ⟨expand_m hp,expand_p (J:=(J:ℤ)) (by exact_mod_cast hj) hq⟩

theorem both_pos {X t : ℕ} (ht : 2≤t) (ha : 0<X%3^t) :
    0<minus t X ∧ 0<plus t X := by
  have h1 : 3 ∣ 3^t := dvd_pow_self 3 (by omega)
  have h2 : 1<3^t := Nat.one_lt_pow (by omega) (by decide)
  have pos {w : ℕ} (h : ¬3 ∣ w) : 0<w^2*X%3^(3*t) := by
    by_contra! hn
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h).pow (3*t) 2
    have hx : 3^(3*t) ∣ X := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (by omega))
    have hz := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 3 (by omega : t≤3*t)).trans hx)
    omega
  exact ⟨pos (by omega : ¬3 ∣ 3^t-1),pos (by omega : ¬3 ∣ 3^t+1)⟩

end Joint
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Joint.three_mod
#print axioms HalfRuns.Joint.expand_m
#print axioms HalfRuns.Joint.expand_p
#print axioms HalfRuns.Joint.low_expand
#print axioms HalfRuns.Joint.frame_values
#print axioms HalfRuns.Joint.both_pos
