import RotateTrit
import TerminalRule

namespace HalfRuns
namespace Cyclic
open Cross Inverse Terminal

def R (u : ℕ) := Inverse.repr (fun _ => 1) u

theorem geom_R (u : ℕ) : 2*R u+1=3^u := geom u

theorem block_rel {X t u : ℕ} (ht : 3≤t) (hu : t+2≤u) (hr : u<2*t) (hx : X%27=9)
    (h : Law t X 1 1) (g : Law u X 0 1) :
    (3^t+1)*Inverse.repr (clean X 1) u+3*(3^t)^2 ≡ 0 [MOD R u] := by
  have he := add_value ht hu hr hx h
  have ha := geom_R u
  have h1 : R u ∣ 3^u-1 := ⟨2,by omega⟩
  have hv := (rotate (clean_period (by omega : 3≤u) (by omega : t<u) rfl g)).of_dvd h1
  let W := Inverse.repr (clean X 1) u
  let V := Inverse.repr (fun i => clean X 1 (i+t)) u
  change W+V+3^(t+1)=R u at he
  change 3^t*V ≡ W [MOD R u] at hv
  have hh : 3^t*(W+V+3^(t+1)) ≡ 0 [MOD R u] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [he];exact dvd_mul_left _ _)
  rw [show 3^t*(W+V+3^(t+1))=3^t*W+3^t*V+3*(3^t)^2 by rw [pow_succ];ring] at hh
  change (3^t+1)*W+3*(3^t)^2 ≡ 0 [MOD R u]
  rw [add_mul,one_mul]
  exact (((hv.add_left _).add_right _).symm.trans hh)

theorem reduce {t X : ℕ} (hx : X%27=9) (ht : 3≤t)
    (f : Record t X 1) (hm : MirrorDigits (3*t+1) X) :
    X ≡ 3*Inverse.repr (clean X 1) t+3 [MOD R t] := by
  have ha := geom_R t
  have hj : 3^t ≡ 1 [MOD R t] := by
    rw [← ha,mul_comm 2,add_comm]
    exact Nat.add_mul_mod_self_left _ _ _
  obtain ⟨A,B,C,hA,_,_,hX,hb⟩ := f.shape
  have h1 := first_equal ht hx (fun i hi => hm i (by omega))
  have h2 := (((hj.mul_right B).add_left A).add ((hj.pow 2).mul_right C)).add (hj.pow 3)
  rw [← hX,one_mul,one_pow,one_pow,one_mul] at h2
  rwa [show 3*Inverse.repr (clean X 1) t+3=A+B+C+1 by omega]

/-- Cleared simultaneous residue tests for the two actual squares. -/
structure Pair (t u x y : ℕ) : Prop where
  first : (3^t+1)*x^2+9*(3^t)^2 ≡ 3*(3^t+1) [MOD R u]
  second : (3^t+1)*y^2+9*(3^t)^2 ≡ 4*(3^t+1) [MOD R u]

theorem pair {t u x y s r : ℕ} (hw : SFAWindow (3*u+1) x y) (ht : 3≤t)
    (hu : t<u) (hr : u<2*t) (hx : x^2%27=9) (hm : MirrorDigits (3*u+1) (x^2))
    (hs : Small t (x^2) s) (hg : Small u (x^2) r) : Pair t u x y := by
  obtain ⟨_,rfl,rfl,_⟩ := Terminal.double hw ht hu hr hx hm hs hg
  obtain ⟨h,g,hc,he,_⟩ := overlapping ht hu hr hx hm hs hg
  obtain ⟨_,b,f⟩ := end_shape hw (by omega) hx hm hg
  have hb : b=1 := by
    obtain ⟨A,B,C,ha,hb,_,_,hj⟩ := f.shape
    have hz := Inverse.fixed (by omega : 3≤u) hx hm (by decide : 0≤1) g
    dsimp only at hz
    omega
  subst b
  have h1 := reduce hx (by omega) f hm
  have h2 := block_rel ht (by omega) hr hx h g
  have h3 : (3^t+1)*x^2+9*(3^t)^2 ≡ 3*(3^t+1) [MOD R u] := by
    apply ((h1.mul_left (3^t+1)).add_right _).trans
    rw [show (3^t+1)*(3*Inverse.repr (clean (x^2) 1) u+3)+9*(3^t)^2=
      3*(3^t+1)+3*((3^t+1)*Inverse.repr (clean (x^2) 1) u+3*(3^t)^2) by ring]
    simpa using (h2.mul_left 3).add_left (3*(3^t+1))
  have hy : y^2 ≡ x^2+1 [MOD R u] := by
    have h4 := hw.1
    rw [pow_succ' 3 (3*u),mul_comm 3 u,pow_mul 3 u 3] at h4
    have h5 := geom_R u
    have h6 : y^2=x^2+1+R u*(3*((3^u)^2+3^u+1)) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      linear_combination h4-3*((3^u)^2+3^u+1)*h5
    rw [h6]
    exact Nat.add_mul_mod_self_left _ _ _
  refine ⟨h3,?_⟩
  apply ((hy.mul_left (3^t+1)).add_right _).trans
  rw [show (3^t+1)*(x^2+1)+9*(3^t)^2=(3^t+1)*x^2+9*(3^t)^2+(3^t+1) by ring,
      show 4*(3^t+1)=3*(3^t+1)+(3^t+1) by ring]
  exact h3.add_right _

end Cyclic
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cyclic.geom_R
#print axioms HalfRuns.Cyclic.block_rel
#print axioms HalfRuns.Cyclic.reduce
#print axioms HalfRuns.Cyclic.pair
