import SmoothBase
import Repunit105

namespace HalfRuns
namespace Tune

structure Band (A J : ℕ) : Prop where
  lo : 5*J<4*A
  hi : 10*A<13*J

structure Cone (T D E : ℕ) : Prop where
  eq : T^2=2*D*E+1
  big : 100≤D
  low : 3*D<T
  upp : 3*T<10*D
  lo : 9*D<2*E
  hi : 5*E<29*D

theorem Base.cone {T A J d e : ℕ} (b : Base T A J d e) (c : Band A J) :
    Cone T (A*d) (4*J*e) := by
  let D := A*d
  let E := 4*J*e
  have ht := b.large
  have ha := b.apos
  have hj := b.jpos
  have h0 : 0<d := by
    have hh := b.neg
    by_contra! he
    rw [show d=0 by omega,mul_zero] at hh
    omega
  have h1 : T^2=2*D*E+1 := by
    have hs := congrArg (fun z => z*(2*A*e)) b.neg
    rw [b.pos] at hs
    have hp := congrArg (fun z => (4*J*d)*z) b.pos
    dsimp [D,E]
    nlinarith only [hs,hp,b.neg]
  have h2 : 3*D<T := by
    have hg := Nat.mul_lt_mul_of_pos_right c.hi h0
    dsimp [D]
    nlinarith only [hg,b.neg,Nat.zero_le (J*d)]
  have h3 : 3*T<10*D := by
    have hg := Nat.mul_lt_mul_of_pos_right c.lo h0
    have hp : 5*T<16*D+5 := by
      dsimp [D]
      nlinarith only [hg,b.neg]
    omega
  have h4 : 100≤D := by omega
  have h5 : 9*D<2*E := by
    have hg : (3*D+1)^2≤T^2 := Nat.pow_le_pow_left (by omega) _
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    nlinarith only [h1,hg,h4]
  have h6 : 5*E<29*D := by
    have hg : (3*T)^2≤(10*D)^2 := Nat.pow_le_pow_left h3.le _
    apply Nat.lt_of_mul_lt_mul_left (a:=18*D)
    nlinarith only [h1,hg,sq_nonneg D]
  exact ⟨h1,h4,h2,h3,h5,h6⟩

theorem Base.common {T A J d e : ℕ} (b : Base T A J d e)
    (k : ℕ) (h1 : k ∣ A*d) (h2 : k ∣ 4*J*e) : k ∣ 2 := by
  rw [mul_assoc 4] at h2
  have hk : k ∣ 4 := (b.cop.coprime_dvd_left h1).dvd_of_dvd_mul_right h2
  have hv : k ∣ (A*d)%4 := (Nat.dvd_mod_iff hk).mpr h1
  rwa [b.parity] at hv

theorem Base.five_free {T A J d e : ℕ} (b : Base T A J d e) : ¬ 5 ∣ 4*J*e := by
  rw [mul_assoc 4]
  intro h
  have h4 := (b.cop.coprime_dvd_left b.five).dvd_of_dvd_mul_right h
  exact (by decide : ¬5 ∣ 4) h4

theorem Base.identity {T A J d e x : ℕ} (b : Base T A J d e)
    (hx : A*d+2*x=4*J*e) :
    8*A*J*x+A^2*T=8*J^2*T+(A^2+8*J^2) := by
  have h1 := congrArg (fun z => 4*A*J*z) hx
  have h2 := congrArg (fun z => A^2*z) b.neg
  have h3 := congrArg (fun z => 8*J^2*z) b.pos
  nlinarith only [h1,h2,h3]

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.Base.cone
#print axioms HalfRuns.Tune.Base.common
#print axioms HalfRuns.Tune.Base.five_free
#print axioms HalfRuns.Tune.Base.identity
