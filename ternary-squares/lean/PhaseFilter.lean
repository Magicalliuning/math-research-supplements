import Conjugate
import TerminalClasses

namespace HalfRuns
namespace Phase
open Terminal Cyclic

def OK (d : ℕ) : Prop :=
  d%13=1 ∨ d%13=3 ∨ d%13=4 ∨ d%13=6 ∨ d%13=8 ∨ d%13=10

theorem positive {d y : ℕ} (hp : d%6=3) (hd : ¬13 ∣ d)
    (hy : y^2 ≡ 10+3*3^d [MOD phi (3^d)]) : OK d := by
  have h0 : 27≤3^d := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤d)
  have h := reduce_78 hp (by omega) (seventy_nine (odd_four (by omega : d%2=1)) h0 hy)
  unfold Allowed at h
  unfold OK
  omega

theorem negative {d y : ℕ} (hp : d%6=3) (hd : ¬13 ∣ d)
    (hy : y^2 ≡ 10+3*(3^d)^2 [MOD phi (3^d)]) : OK (12*d) := by
  have h0 : 27≤3^d := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤d)
  have h := conjugate (odd_four (by omega : d%2=1)) h0 hy
  have hm := exponent_mod (t:=d) (d:=78) (m:=316) (by decide)
  have he : (10+3*3^d)%316=(10+3*3^(d%78))%316 := (hm.mul_left 3).add_left 10
  have hf : phi (3^d)%316=phi (3^(d%78))%316 := ((hm.pow 2).add hm).add_right 1
  rw [he,hf] at h
  by_contra hn
  have h1 : d%78=15 ∨ d%78=21 ∨ d%78=27 ∨ d%78=45 ∨ d%78=63 ∨ d%78=69 := by
    by_contra hbad
    have h39 : d%78≠39 := by
      intro h39
      apply hd
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_mod_of_dvd d (by decide : 13∣78),h39]
    have h6 : d%78%6=3 := (Nat.mod_mod_of_dvd d (by decide : 6∣78)).trans hp
    have h78 : d%78<78 := Nat.mod_lt _ (by decide)
    have hg : d%78=3 ∨ d%78=9 ∨ d%78=33 ∨ d%78=51 ∨ d%78=57 ∨ d%78=75 := by
      clear h hm he hf h0 hn hd hp
      generalize hz : d%78=z at h6 h78 h39 hbad ⊢
      omega
    apply hn
    unfold OK
    have hm13 := Nat.mod_mod_of_dvd d (by decide : 13∣78)
    have hh : 12*d%13=(12%13*(d%78%13))%13 := by rw [hm13,← Nat.mul_mod]
    rw [hh]
    rcases hg with hg|hg|hg|hg|hg|hg <;> rw [hg] <;> decide
  rcases h1 with h1|h1|h1|h1|h1|h1 <;> rw [h1] at h
  · rw [show (10+3*3^15)%316=263 by decide,show phi (3^15)%316=105 by decide] at h
    norm_num at h
  · rw [show (10+3*3^21)%316=219 by decide,show phi (3^21)%316=149 by decide] at h
    norm_num at h
  · rw [show (10+3*3^27)%316=59 by decide,show phi (3^27)%316=249 by decide] at h
    norm_num at h
  · rw [show (10+3*3^45)%316=35 by decide,show phi (3^45)%316=149 by decide] at h
    norm_num at h
  · rw [show (10+3*3^63)%316=55 by decide,show phi (3^63)%316=241 by decide] at h
    norm_num at h
  · rw [show (10+3*3^69)%316=267 by decide,show phi (3^69)%316=17 by decide] at h
    norm_num at h

end Phase
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Phase.positive
#print axioms HalfRuns.Phase.negative
