import SharpExact
import SharpPatterns
import SharpResult

namespace HalfRuns
namespace Sharp
open Tail

theorem residue_bound (t X W : ℕ) : (((W^2*X%3^(3*t+1)):ℕ):ℤ)<3*((3:ℤ)^t)^3 := by
  have h := Nat.mod_lt (W^2*X) (show 0<3^(3*t+1) by positivity)
  conv_rhs at h => rw [pow_succ',mul_comm 3 t,pow_mul]
  exact_mod_cast h

theorem attained_minus {t e : ℕ} (he : 2≤e) (ht : e<t) :
    ∃ Z : ℕ, Legal (3*t+1) Z ∧ Z%3^(e+1)=3^e ∧ 2*km t Z+3^e=3*(3^t)^2 := by
  obtain ⟨A,B,C,f,ha,hb,hc,h3⟩ := pattern_minus he ht
  let Z := pack t A B C 1
  have ht1 : 1<3^t := Nat.one_lt_pow (by omega) (by decide)
  have ht3 : (3:ℤ) ∣ 3^t := dvd_pow_self _ (by omega)
  have hr : 9≤3^e := Nat.pow_le_pow_right (by decide : 0<3) he
  have hh : 3*3^e≤3^t := by rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide : 0<3) ht
  have hx : (Z:ℤ)=A+(3:ℤ)^t*B+((3:ℤ)^t)^2*C+((3:ℤ)^t)^3*1+3*((3:ℤ)^t)^3*0 := by
    unfold Z pack
    push_cast
    ring
  obtain ⟨z,hz⟩ := cast_residue (km_mod t Z)
  rw [Nat.cast_sub ht1.le,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hz
  obtain ⟨w,hw⟩ := three_expand ht3 hx hz
  have hv := exact_minus (T:=(3:ℤ)^t) (R:=(3:ℤ)^e) (A:=(A:ℤ)) (B:=(B:ℤ)) (C:=(C:ℤ))
    (K:=(km t Z:ℤ)) (by exact_mod_cast hr) (by exact_mod_cast hh)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
    (by exact_mod_cast h3) (dvd_pow_self _ (by omega)) (by omega)
    (residue_bound t Z (3^t-1)) hw
  exact ⟨Z,f.word,f.low,by exact_mod_cast hv⟩

theorem attained_plus {t e : ℕ} (he : 2≤e) (ht : e<t) :
    ∃ Z : ℕ, Legal (3*t+1) Z ∧ Z%3^(e+1)=3^e ∧
      6*kp t Z=9*(3^t)^2+5*3^e*3^t+6*3^e := by
  obtain ⟨A,B,C,f,ha,hb,hc,h9⟩ := pattern_plus he ht
  subst A
  let Z := pack t (3^e) B C 0
  have ht3 : (3:ℤ) ∣ 3^t := dvd_pow_self _ (by omega)
  have hr : 9≤3^e := Nat.pow_le_pow_right (by decide : 0<3) he
  have hh : 3*3^e≤3^t := by rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide : 0<3) ht
  have hx : (Z:ℤ)=3^e+(3:ℤ)^t*B+((3:ℤ)^t)^2*C+((3:ℤ)^t)^3*0+3*((3:ℤ)^t)^3*0 := by
    unfold Z pack
    push_cast
    ring
  obtain ⟨z,hz⟩ := cast_residue (kp_mod t Z)
  push_cast at hz
  obtain ⟨w,hw⟩ := plus_expand ht3 hx hz
  rw [zero_add] at hw
  have hv := exact_plus (T:=(3:ℤ)^t) (R:=(3:ℤ)^e) (B:=(B:ℤ)) (C:=(C:ℤ))
    (K:=(kp t Z:ℤ)) (by exact_mod_cast hr) (by exact_mod_cast hh)
    (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast h9) ht3 (by omega)
    (residue_bound t Z (3^t+1)) hw
  exact ⟨Z,f.word,f.low,by exact_mod_cast hv⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.residue_bound
#print axioms HalfRuns.Sharp.attained_minus
#print axioms HalfRuns.Sharp.attained_plus
