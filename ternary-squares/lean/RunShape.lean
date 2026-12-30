import CrossCore

namespace HalfRuns
namespace Span
open Sharp Cross Tail

theorem general_face {X t e : ℕ} (he : 2≤e) (ht : e<t) (hx : 3^e ∣ X)
    (hn : ¬3^(e+1) ∣ X) (hm : MirrorDigits (3*t+1) X) :
    Face t e (X%3^t) (block X t t) (block X (t+t) t) (block X (t+t+t) 1) := by
  refine ⟨he,ht,(Nat.dvd_mod_iff (pow_dvd_pow 3 ht.le)).mpr hx,
    fun h => hn ((Nat.dvd_mod_iff (pow_dvd_pow 3 ht)).mp h),hm t (by omega),
    block_small hm (by omega),block_small hm (by omega),?_,?_,Coupled.mirror_block hm (by omega),
    Coupled.mirror_block hm (by omega)⟩
  · have h := block_small hm (show (t+t+t)+1≤3*t+1 by omega)
    omega
  · intro i hi
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hi)]
    exact hm i (by omega)

theorem general_shape {t X s e : ℕ} (he : 2≤e) (ht : e<t) (hx : 3^e ∣ X)
    (hn' : ¬3^(e+1) ∣ X) (hm : MirrorDigits (3*t+1) X) (hs : Small t X s) :
    ∃ J : ℕ, (s=0 ∧ J=block X t t ∨ s=1 ∧ 2*J+2*block X t t+1=3^t) ∧
      Face t e (X%3^t) J (block X (t+t) t) (block X (t+t+t) 1) ∧
      X%3^t+block X (t+t) t=2*J+2 ∧ block X (t+t+t) 1+s=1 := by
  let A := X%3^t
  let B := block X t t
  let C := block X (t+t) t
  let D := block X (t+t+t) 1
  have f : Face t e A B C D := general_face he ht hx hn' hm
  have h3 : 3 ∣ 3^t := dvd_pow_self _ (by omega)
  have ht1 : 1<3^t := Nat.one_lt_pow (by omega) (by decide)
  have hn : ¬3^(3*t+1) ∣ X := fun h => hn' ((pow_dvd_pow 3 (by omega : e+1≤3*t+1)).trans h)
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
    have hj := (f.to_branch he).not_zero
    refine ⟨B,Or.inl ⟨rfl,rfl⟩,f,he,?_⟩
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
    have hj := (f'.to_branch he).not_zero
    refine ⟨J,Or.inr ⟨rfl,hJ⟩,f',he,?_⟩
    change D+1=1
    omega

end Span
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Span.general_face
#print axioms HalfRuns.Span.general_shape
