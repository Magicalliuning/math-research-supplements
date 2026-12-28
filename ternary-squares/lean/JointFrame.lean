import JointCarry
import SharpWords

namespace HalfRuns
namespace Joint
open Sharp Tail

def lead (t : ℕ) := 3^(t-1)
def half (t : ℕ) := lead t/2

theorem scale {t : ℕ} (ht : 2≤t) : 3^t=3*lead t ∧ 3≤lead t ∧ 2*half t+1=lead t := by
  have h1 : 3^t=3*lead t := by unfold lead;rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have h2 : 3≤lead t := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤t-1)
  exact ⟨h1,h2,ones_eq (t-1)⟩

theorem leading_side {t X : ℕ} (ht : 2≤t) (h : Legal t X) :
    X≤half t ∨ lead t≤X := by
  rcases le_or_gt (lead t) X with h1|h1
  · exact Or.inr h1
  have h2 : 2*(X%lead t)<lead t := h.mirror (t-1) (by omega)
  rw [Nat.mod_eq_of_lt h1] at h2
  have h3 := (scale ht).2.2
  omega

theorem make_frame {t A B C : ℕ} (ht : 2≤t) (hA : Legal t A) (hB : Legal t B)
    (hC : Legal t C) (hp : 0<A) :
    ∃ J : ℕ, Frame ((3:ℤ)^t) (lead t) (half t) A B C J := by
  obtain ⟨hs,hu,hm⟩ := scale ht
  let J := lead t+half t-B
  have hb := hB.small
  have h1 : J+B=lead t+half t := by dsimp [J];omega
  have h2 : 2*J+2*B+1=3^t := by omega
  have hJ : Legal t J := ⟨by omega,complement hB.mirror h2⟩
  have h3 := leading_side ht hB
  have h4 := leading_side ht hJ
  have h5 := leading_side ht hC
  refine ⟨J,by exact_mod_cast hs,by exact_mod_cast hu,by exact_mod_cast hm,by omega,
    by exact_mod_cast hA.small,by omega,by omega,by omega,by exact_mod_cast hC.small,
    by omega,?_,?_,?_,?_⟩
  · omega
  · exact_mod_cast h5
  · intro he
    exact_mod_cast binary_line hA.mirror hB.mirror hC.mirror hA.fit hB.fit (by omega)
  · intro he
    exact_mod_cast binary_line hA.mirror hJ.mirror hC.mirror hA.fit hJ.fit (by omega)

theorem three_split {t X : ℕ} (hm : MirrorDigits (3*t) X) :
    ∃ A B C : ℕ, A=X%3^t ∧ Legal t A ∧ Legal t B ∧ Legal t C ∧
      X%3^(3*t)=A+3^t*B+(3^t)^2*C := by
  let B := block X t t
  let C := block X (t+t) t
  have hb : 2*B<3^t := block_small hm (by omega : t+t≤3*t)
  have hc : 2*C<3^t := block_small hm (by omega : (t+t)+t≤3*t)
  refine ⟨X%3^t,B,C,rfl,⟨Nat.mod_lt _ (by positivity),?_⟩,
    ⟨by omega,Coupled.mirror_block hm (by omega : t+t≤3*t)⟩,
    ⟨by omega,Coupled.mirror_block hm (by omega : (t+t)+t≤3*t)⟩,?_⟩
  · intro i hi
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hi)]
    exact hm i (by omega)
  · rw [show 3*t=t+t+t by omega,two_chunks X (t+t) t,two_chunks X t t,
      pow_add 3 t t,← pow_two]

end Joint
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Joint.scale
#print axioms HalfRuns.Joint.leading_side
#print axioms HalfRuns.Joint.make_frame
#print axioms HalfRuns.Joint.three_split
