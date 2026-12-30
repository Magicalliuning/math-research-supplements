import ThreeBlock
import FactorBounds

namespace HalfRuns
namespace Tail

/-- Generic rational obstruction, stated with a divisibility test rather
than a modular inverse. The numerator and denominator need not be coprime. -/
theorem rational_first {L x y t a b : ℕ} (hw : SFAWindow L x y)
    (ht : 0<t) (hl : 3*t+1≤L) (ha : 0<a) (hb : a≤b)
    (hc : b.Coprime 3) (hr : b*x^2 ≡ a [MOD 3^(3*t+1)])
    (hd : b ∣ (3^t-1)^2*a) : SFAFirst L (x^2) := by
  obtain ⟨K,hK⟩ := hd
  have hp : 0<b := by omega
  have hT : 0<3^t-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow ht.ne' (by decide))
  have hk : 0<K := by
    have h : 0<(3^t-1)^2*a := by positivity
    rw [hK] at h
    exact Nat.pos_of_mul_pos_left h
  have hk' : K≤(3^t-1)^2 := by
    apply le_of_mul_le_mul_left _ hp
    rw [← hK,mul_comm b]
    exact Nat.mul_le_mul_left _ hb
  apply three_first hw ht hl hk hk'
  have hh := hr.mul_left ((3^t-1)^2)
  rw [hK,mul_left_comm] at hh
  rw [Nat.modEq_iff_dvd] at hh ⊢
  rw [Nat.cast_mul b,Nat.cast_mul b,← mul_sub] at hh
  exact cast_coprime_cancel (hc.symm.pow_left _) hh

theorem square_first {L x y t P Q : ℕ} (hw : SFAWindow L x y)
    (ht : 0<t) (hl : 3*t+1≤L) (hp : 0<P) (hq : P≤Q)
    (hr : Q^2*x^2 ≡ P^2 [MOD 3^(3*t+1)])
    (hd : Q ∣ 3^t-1) : SFAFirst L (x^2) := by
  have hc : Nat.Coprime 3 Q := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    intro hz
    have := hz.trans hd
    have h3 := dvd_pow_self 3 ht.ne'
    have h1 : 1<3^t := Nat.one_lt_pow ht.ne' (by decide)
    omega)
  exact rational_first hw ht hl (by positivity) (Nat.pow_le_pow_left hq 2)
    (hc.symm.pow_left 2) hr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _)

theorem pair_bound {H A B D E y : ℕ} (hH : 1<H) (hy : y<H) (hs : D+E=2*y)
    (hd : B*D+A=A*H) (he : 2*A*E=B*(H+1)) :
    2*A^2+B^2 ≤ 4*A*B := by
  have hh : (2*A^2+B^2)*H+2*B^2=(2*A^2+B^2)+4*A*B*y := by
    linear_combination 2*A*hd.symm + B*he.symm + 2*A*B*hs
  have ha := Nat.mul_le_mul_left (4*A*B) (show y+1≤H from hy)
  by_contra! hn
  have hb := Nat.mul_lt_mul_of_pos_left hH (Nat.sub_pos_of_lt hn)
  have h1 : (2*A^2+B^2-4*A*B)+4*A*B=2*A^2+B^2 := Nat.sub_add_cancel hn.le
  nlinarith only [ha,hb,h1,hh,Nat.zero_le (B^2),
    congrArg (fun n : ℕ => n*H) h1]

theorem pair_mod {H A B D E X : ℕ} (hd : B*D+A=A*H)
    (he : 2*A*E=B*(H+1)) (hx : E^2+D^2=4*X+2*D*E) :
    (4*A*B)^2*X ≡ (2*A^2+B^2)^2 [MOD H] := by
  have hd' : (B:ℤ)*D+A=(A:ℤ)*H := by exact_mod_cast hd
  have he' : 2*(A:ℤ)*E=(B:ℤ)*(H+1) := by exact_mod_cast he
  have hx' : (E:ℤ)^2+D^2=4*(X:ℤ)+2*(D:ℤ)*E := by exact_mod_cast hx
  have h1 : 2*(A:ℤ)*B*((E:ℤ)-D) ≡ 2*(A:ℤ)^2+B^2 [ZMOD H] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2*(A:ℤ)^2-B^2,?_⟩
    linear_combination 2*(A:ℤ)*hd' - (B:ℤ)*he'
  have h2 := h1.pow 2
  rw [show (2*(A:ℤ)*B*((E:ℤ)-D))^2=(4*(A:ℤ)*B)^2*X by
    linear_combination 4*(A:ℤ)^2*B^2*hx'] at h2
  rw [Nat.modEq_iff_dvd]
  push_cast
  exact h2.dvd

/-- h can be even or odd. (D,E) can be (y-x,y+x) or the reverse.
This is an order restriction on the ratio denominator 4AB, not on D or E. -/
theorem even_return {h t x y D E A B : ℕ} (hw : SFAWindow (2*h) x y)
    (ht : 0<t) (hl : 3*t<h) (ha : 0<A) (hs : D+E=2*y)
    (hd : B*D+A=A*3^h) (he : 2*A*E=B*(3^h+1))
    (hx : E^2+D^2=4*x^2+2*D*E) (hr : 4*A*B ∣ 3^t-1) :
    SFAFirst (2*h) (x^2) := by
  have hH : 1<3^h := Nat.one_lt_pow (by omega : h≠0) (by decide)
  have hy : y<3^h := by
    have hz := hw.1
    have hhi := hw.2.1
    rw [mul_comm 2 h,pow_mul] at hz hhi
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  exact square_first hw ht (by omega) (by positivity) (pair_bound hH hy hs hd he)
    ((pair_mod hd he hx).of_dvd (pow_dvd_pow 3 hl)) hr

end Tail
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tail.rational_first
#print axioms HalfRuns.Tail.square_first
#print axioms HalfRuns.Tail.pair_bound
#print axioms HalfRuns.Tail.pair_mod
#print axioms HalfRuns.Tail.even_return
