import SignSquare

namespace HalfRuns
namespace Terminal

theorem nonnegative {x r M : ℕ} (h : x^2 ≡ r [MOD M]) : 0≤jacobiSym r M := by
  have he := Int.natCast_modEq_iff.mpr h
  rw [← jacobiSym.mod_left' (b:=M) he,Nat.cast_pow,jacobiSym.pow_left]
  exact sq_nonneg _

theorem odd_power {x t M : ℕ} (h : x^2 ≡ 3*(3^t)^2 [MOD M])
    (hm : M%12=7) : False := by
  have ho : Odd M := ⟨M/2,by omega⟩
  have h1 : jacobiSym 3 M= -1 := by
    rw [jacobiSym.mod_right 3 ho]
    change jacobiSym 3 (M%12)= -1
    rw [hm]
    norm_num
  have h2 := nonnegative h
  push_cast at h2
  rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.pow_left,h1] at h2
  have h3 : ((-1:ℤ)^t)^2=1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  rw [h3] at h2
  omega

theorem two_symbol {M : ℕ} (hm : M%24=19) : jacobiSym 6 M=1 ∨ jacobiSym 6 M= -1 := by
  have ho : Odd M := ⟨M/2,by omega⟩
  rw [jacobiSym.mod_right 6 ho]
  change jacobiSym 6 (M%24)=1 ∨ jacobiSym 6 (M%24)= -1
  rw [hm]
  norm_num

/-- A moving numerator m with M congruent to 7 modulo 4m. -/
theorem seven {x m M : ℕ} (hm : M%24=19) (hd : M%(4*m)=7)
    (h5 : m%7=5) (hx : x^2 ≡ 36*m [MOD M]) : False := by
  have ho : Odd M := ⟨M/2,by omega⟩
  have h1 : jacobiSym m M= -1 := by
    rw [jacobiSym.mod_right _ ho]
    change jacobiSym m (M%(4*m))= -1
    rw [hd,jacobiSym.mod_left]
    have h2 : (m:ℤ)%7=5 := by omega
    norm_num [h2]
  have h2 := nonnegative hx
  rw [Nat.cast_mul,show ((36:ℕ):ℤ)=6^2 by decide,jacobiSym.mul_left,
    jacobiSym.pow_left,h1] at h2
  rcases two_symbol hm with h|h <;> rw [h] at h2 <;> norm_num at h2

theorem modulus {T : ℕ} (h : T%24=9) : (T^2+T+1)%24=19 := by
  rw [Nat.add_mod,Nat.add_mod (T^2),Nat.pow_mod,h]

theorem six_mod {t : ℕ} (ht : 0<t) (hd : 6 ∣ t) : 3^t%84=57 := by
  obtain ⟨a,rfl⟩ := hd
  rw [pow_mul]
  induction a with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n;decide
    rw [pow_succ,Nat.mul_mod,ih (by omega)]
    decide

theorem tag_one {t x : ℕ} (ht : 0<t) (hd : 6 ∣ t)
    (h : x^2 ≡ 9+3*3^t [MOD (3^t)^2+3^t+1]) : False := by
  have h1 := six_mod ht hd
  have h2 := Sharp.nine_mod ht (by omega)
  let m := (3^t+3)/12
  have h3 : 3^t+3=12*m := by dsimp [m];omega
  have h4 : m%7=5 := by omega
  have h5 : 9+3*3^t=36*m := by omega
  rw [h5] at h
  refine seven (modulus h2) ?_ h4 h
  have h6 : (3^t)^2+3^t+1=7+4*m*(3*(3^t-2)) := by
    have hh : 2≤3^t := by omega
    rw [show 4*m*(3*(3^t-2))=12*m*(3^t-2) by ring,← h3]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
    rw [hk,Nat.add_sub_cancel_left]
    ring
  rw [h6,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 7<4*m)]

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.nonnegative
#print axioms HalfRuns.Terminal.odd_power
#print axioms HalfRuns.Terminal.two_symbol
#print axioms HalfRuns.Terminal.seven
#print axioms HalfRuns.Terminal.modulus
#print axioms HalfRuns.Terminal.six_mod
#print axioms HalfRuns.Terminal.tag_one
