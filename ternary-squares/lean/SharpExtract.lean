import SharpFace

namespace HalfRuns
namespace Sharp
open Tail

theorem extract {t e X : ℕ} (he : 2≤e) (ht : e<t) (hx : 3^e ∣ X) (hn : ¬3^(e+1) ∣ X)
    (hm : MirrorDigits (3*t+1) X) :
    ∃ A B C D : ℕ, Face t e A B C D ∧ A=X%3^t ∧
      ∃ r : ℤ, (X:ℤ)=A+(3:ℤ)^t*B+((3:ℤ)^t)^2*C+((3:ℤ)^t)^3*D+3*((3:ℤ)^t)^3*r := by
  let A := X%3^t
  let B := block X t t
  let C := block X (t+t) t
  let D := block X (t+t+t) 1
  have h0 : 3^e ∣ A := (Nat.dvd_mod_iff (pow_dvd_pow 3 ht.le)).mpr hx
  have h1 : ¬3^(e+1) ∣ A := fun h => hn ((Nat.dvd_mod_iff (pow_dvd_pow 3 ht)).mp h)
  have ha : MirrorDigits t A := by
    intro i hi
    dsimp [A]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hi)]
    exact hm i (by omega)
  have hb : MirrorDigits t B := Coupled.mirror_block hm (by omega : t+t≤3*t+1)
  have hc : MirrorDigits t C := Coupled.mirror_block hm (by omega : (t+t)+t≤3*t+1)
  have hA : 2*A<3^t := hm t (by omega)
  have hB : 2*B<3^t := block_small hm (by omega : t+t≤3*t+1)
  have hC : 2*C<3^t := block_small hm (by omega : (t+t)+t≤3*t+1)
  have hD : D≤1 := by
    have h1 : 2*D<3^1 := block_small hm (by omega : (t+t+t)+1≤3*t+1)
    omega
  obtain ⟨r,hr⟩ := four_parts X t
  refine ⟨A,B,C,D,⟨he,ht,h0,h1,hA,hB,hC,hD,ha,hb,hc⟩,rfl,r,?_⟩
  exact_mod_cast hr

theorem plus_expand {X T K A B C D r z : ℤ} (ht : 3 ∣ T)
    (hx : X=A+T*B+T^2*C+T^3*D+3*T^3*r) (hk : (T+1)^2*X=K+3*T^3*z) :
    ∃ w : ℤ, K=A+T*(B+2*A)+T^2*(A+C+2*B+T*(D+2*C+B+3*w)) := by
  obtain ⟨d,hd⟩ := ht
  refine ⟨d*(C+2*D+T*D)+r*(T+1)^2-z,?_⟩
  linear_combination -hk + (T+1)^2*hx + T^3*(C+2*D+T*D)*hd

theorem cast_residue {t X W K : ℕ} (h : W^2*X ≡ K [MOD 3^(3*t+1)]) :
    ∃ z : ℤ, (W:ℤ)^2*X=K+3*((3:ℤ)^t)^3*z := by
  rw [pow_succ',mul_comm 3 t,pow_mul,Nat.modEq_iff_dvd] at h
  obtain ⟨z,hz⟩ := h
  push_cast at hz
  exact ⟨-z,by linear_combination -hz⟩

theorem nonzero {t W X K : ℕ} (hw : ¬3 ∣ W) (hx : ¬3^(3*t+1) ∣ X)
    (h : W^2*X ≡ K [MOD 3^(3*t+1)]) : 0<K := by
  by_contra! hh
  rw [show K=0 by omega] at h
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hw).pow (3*t+1) 2
  exact hx (hc.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp h))

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.extract
#print axioms HalfRuns.Sharp.plus_expand
#print axioms HalfRuns.Sharp.cast_residue
#print axioms HalfRuns.Sharp.nonzero
