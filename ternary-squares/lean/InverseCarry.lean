import InverseBlocks
import InverseValues
import SharpAttain

namespace HalfRuns
namespace Inverse
open Sharp Cross Tail

theorem param_values {t X s : ℕ} (ht : 3≤t) (hx : X%27=9)
    (hm : MirrorDigits (3*t+1) X) (hs : s≤1) (h : Law t X s 1) :
    (Small t X s ↔ (s=0 ∨ 2*(X%3^t)+9<3^t)) := by
  let A := X%3^t
  let B := block X t t
  let C := block X (t+t) t
  let D := block X (t+t+t) 1
  have f : Face t 2 A B C D := fixed_face ht hx hm
  obtain ⟨_,ha,ha',hv⟩ := f.size
  have ht0 : 27≤3^t := Nat.pow_le_pow_right (by decide : 0<3) ht
  have ht3 : 3 ∣ 3^t := dvd_pow_self _ (by omega)
  obtain ⟨r,hr⟩ := four_parts X t
  have hr' : (X:ℤ)=A+(3:ℤ)^t*B+((3:ℤ)^t)^2*C+((3:ℤ)^t)^3*D+3*((3:ℤ)^t)^3*r :=
    by exact_mod_cast hr
  have hh : C+8=A ∧ D+s=1 ∧ (s=0 ∧ B+5=A ∨ s=1 ∧ 2*B+2*A=3^t+9) :=
    fixed ht hx hm hs h
  rcases hh with ⟨hc,hd,⟨rfl,hb⟩|⟨rfl,hb⟩⟩
  · obtain ⟨z,hz⟩ := cast_residue (km_mod t X)
    rw [Nat.cast_sub (by omega : 1≤3^t),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hz
    obtain ⟨w,he⟩ := three_expand (by exact_mod_cast ht3) hr' hz
    have hk := minus_value (by exact_mod_cast ht0) (by exact_mod_cast (by omega : 9≤A))
      (by exact_mod_cast (by omega : 2*A+9≤3^t)) (by exact_mod_cast hb)
      (by exact_mod_cast hc) (by exact_mod_cast (by omega : D=1)) (by exact_mod_cast hv)
      (by positivity) (residue_bound t X (3^t-1)) he
    exact ⟨fun _ => Or.inl rfl,fun _ => Or.inl ⟨rfl,by exact_mod_cast hk.1⟩⟩
  · obtain ⟨z,hz⟩ := cast_residue (kp_mod t X)
    push_cast at hz
    obtain ⟨w,he⟩ := plus_expand (by exact_mod_cast ht3) hr' hz
    have hk := plus_value (by exact_mod_cast ht0) (by exact_mod_cast (by omega : 9≤A))
      (by exact_mod_cast (by omega : 2*A+9≤3^t)) (by exact_mod_cast hb)
      (by exact_mod_cast hc) (by exact_mod_cast (by omega : D=0)) (by exact_mod_cast hv)
      (by exact_mod_cast ht3) (by positivity) (residue_bound t X (3^t+1)) he
    simp [Cross.Small]
    exact_mod_cast hk.1

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.param_values
