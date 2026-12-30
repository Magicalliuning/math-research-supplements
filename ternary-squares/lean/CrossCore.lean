import ShortBranch
import TowerSites

namespace HalfRuns
namespace Cross
open Sharp Tail

/-- Direction 0 uses T-1 and direction 1 uses T+1. -/
def Small (t X s : ℕ) : Prop :=
  (s=0 ∧ km t X<2*(3^t)^2) ∨ (s=1 ∧ kp t X<2*(3^t)^2)

theorem fixed_face {X t : ℕ} (ht : 3≤t) (hx : X%27=9) (hm : MirrorDigits (3*t+1) X) :
    Face t 2 (X%3^t) (block X t t) (block X (t+t) t) (block X (t+t+t) 1) := by
  have ha : X%3^t%27=9 := (Nat.mod_mod_of_dvd X (pow_dvd_pow 3 ht)).trans hx
  refine ⟨by decide,ht,by omega,by omega,hm t (by omega),block_small hm (by omega),
    block_small hm (by omega),?_,?_,Coupled.mirror_block hm (by omega),
    Coupled.mirror_block hm (by omega)⟩
  · have h := block_small hm (show (t+t+t)+1≤3*t+1 by omega)
    omega
  · intro i hi
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hi)]
    exact hm i (by omega)

theorem cancel_cube {T A B K M R c : ℤ} (ht : 0<T)
    (h : K=A+T*B+T^2*(M+T*R)) (hk : K=A+T*B+T^2*c) (he : M=c) : R=0 := by
  have h1 : T^3*R=0 := by linear_combination hk-h-T^2*he
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

theorem shape {t X s : ℕ} (ht : 3≤t) (hx : X%27=9)
    (hm : MirrorDigits (3*t+1) X) (hs : Small t X s) :
    ∃ J : ℕ, (s=0 ∧ J=block X t t ∨ s=1 ∧ 2*J+2*block X t t+1=3^t) ∧
      X%3^t+block X (t+t) t=2*J+2 ∧ (J=X%3^t+1 ∨ J+5=X%3^t) ∧
      block X (t+t+t) 1+s=1 := by
  let A := X%3^t
  let B := block X t t
  let C := block X (t+t) t
  let D := block X (t+t+t) 1
  have f : Face t 2 A B C D := fixed_face ht hx hm
  have h3 : 3 ∣ 3^t := dvd_pow_self _ (by omega)
  have ht1 : 1<3^t := Nat.one_lt_pow (by omega) (by decide)
  have hn : ¬3^(3*t+1) ∣ X := fun h => by
    have h' : 27 ∣ X := (pow_dvd_pow 3 (show 3≤3*t+1 by omega)).trans h
    omega
  have hD := f.d
  have ha := f.size.2.2.2
  obtain ⟨r,hr⟩ := four_parts X t
  have hv : (X:ℤ)=A+(3:ℤ)^t*B+((3:ℤ)^t)^2*C+((3:ℤ)^t)^3*D+3*((3:ℤ)^t)^3*r :=
    by exact_mod_cast hr
  rcases hs with ⟨rfl,hk⟩|⟨rfl,hk⟩
  · have hp := nonzero (by omega : ¬3 ∣ 3^t-1) hn (km_mod t X)
    obtain ⟨z,hz⟩ := cast_residue (km_mod t X)
    rw [Nat.cast_sub ht1.le,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hz
    obtain ⟨w,hw⟩ := three_expand (by exact_mod_cast h3) hv hz
    obtain ⟨he,he'⟩ := f.minus (by exact_mod_cast hp) (by exact_mod_cast hk) hw
    have hq := cancel_cube (by positivity) hw (by rw [he'];ring : (km t X:ℤ)=
      A+3^t*((B:ℤ)-2*A)+((3:ℤ)^t)^2*2) (by omega)
    have hj := (f.to_branch he).short ha
    refine ⟨B,Or.inl ⟨rfl,rfl⟩,he,hj,?_⟩
    change D+0=1
    omega
  · have hp := nonzero (by omega : ¬3 ∣ 3^t+1) hn (kp_mod t X)
    obtain ⟨J,hJ,f'⟩ := f.flip
    obtain ⟨z,hz⟩ := cast_residue (kp_mod t X)
    push_cast at hz
    obtain ⟨w,hw⟩ := plus_expand (by exact_mod_cast h3) hv hz
    obtain ⟨he,he'⟩ := f'.plus hJ (by exact_mod_cast hp) (by exact_mod_cast hk) hw
    have hh : (kp t X:ℤ)=A+3^t*((B:ℤ)+2*A)+((3:ℤ)^t)^2*
        ((A:ℤ)+C+2*B-3^t+3^t*(D+2*(C:ℤ)+B+3*w+1)) := by rw [hw];ring
    have hq := cancel_cube (by positivity) hh (by rw [he'];ring : (kp t X:ℤ)=
      A+3^t*((B:ℤ)+2*A)+((3:ℤ)^t)^2*1) (by
        have hJ' : 2*(J:ℤ)+2*B+1=(3:ℤ)^t := by exact_mod_cast hJ
        omega)
    have hj := (f'.to_branch he).short ha
    refine ⟨J,Or.inr ⟨rfl,hJ⟩,he,hj,?_⟩
    change D+1=1
    omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.fixed_face
#print axioms HalfRuns.Cross.cancel_cube
#print axioms HalfRuns.Cross.shape
