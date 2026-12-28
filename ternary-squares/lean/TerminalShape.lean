import CrossCore

namespace HalfRuns
namespace Terminal
open Cross

def phi (T : ℕ) := T^2+T+1

/-- Tag 0 is the J=A+1 case, 1 the J=A-5 case. The terminal
condition is what eliminates the entire positive sign. -/
structure Record (t X b : ℕ) : Prop where
  small : b≤1
  shape : ∃ A B C : ℕ, A=X%3^t ∧ B=block X t t ∧ C=block X (t+t) t ∧
    X=A+3^t*B+(3^t)^2*C+(3^t)^3 ∧
    ((b=0 ∧ B=A+1 ∧ C=A+4) ∨ (b=1 ∧ B+5=A ∧ C+8=A))

theorem leading {t x y : ℕ} (hw : SFAWindow (3*t+1) x y) :
    x^2/3^(t+t+t)=1 := by
  have h1 := hw.2.1
  have h2 := hw.2.2
  rw [pow_succ' 3 (3*t)] at h1 h2
  rw [show t+t+t=3*t by omega]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem end_shape {t x y s : ℕ} (hw : SFAWindow (3*t+1) x y)
    (ht : 3≤t) (hx : x^2%27=9) (hm : MirrorDigits (3*t+1) (x^2))
    (hs : Small t (x^2) s) : s=0 ∧ ∃ b, Record t (x^2) b := by
  obtain ⟨J,hj,hc,hb,hd⟩ := shape ht hx hm hs
  have hl := leading hw
  have hz : block (x^2) (t+t+t) 1=1 := by simp [block,hl]
  rw [hz] at hd
  have hv : s=0 := by omega
  refine ⟨hv,?_⟩
  have he : J=block (x^2) t t := by omega
  subst J
  have h := Nat.mod_add_div (x^2) (3^(t+t+t))
  rw [hl,two_chunks _ (t+t) t,two_chunks _ t t,pow_add 3 (t+t),pow_add 3 t t,
    mul_one,← pow_two,← pow_succ] at h
  rcases hb with hb|hb
  · exact ⟨0,by decide,_,_,_,rfl,rfl,rfl,h.symm,Or.inl ⟨rfl,hb,by omega⟩⟩
  · exact ⟨1,le_refl _,_,_,_,rfl,rfl,rfl,h.symm,Or.inr ⟨rfl,hb,by omega⟩⟩

theorem Record.residue {t X b : ℕ} (f : Record t X b) :
    (b=0 ∧ X ≡ 3*(3^t)^2 [MOD phi (3^t)]) ∨
    (b=1 ∧ X ≡ 9+3*3^t [MOD phi (3^t)]) := by
  obtain ⟨A,B,C,_,_,_,hx,hh⟩ := f.shape
  let T := (3:ℕ)^t
  rcases hh with ⟨h,hb,hc⟩|⟨h,hb,hc⟩
  · left
    refine ⟨h,?_⟩
    have h1 : X=3*T^2+phi T*(A+T) := by
      rw [hx,hb,hc]
      unfold phi T
      ring
    change X ≡ 3*T^2 [MOD phi T]
    rw [h1]
    exact Nat.add_mul_mod_self_left _ _ _
  · right
    refine ⟨h,?_⟩
    have h1 : X=9+3*T+phi T*(C+T-1) := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 3^t≠0)
      unfold T
      have hb' : B=C+3 := by omega
      rw [hx,hz,hb',← hc]
      simp only [Nat.succ_eq_add_one,← add_assoc,Nat.add_sub_cancel]
      unfold phi
      ring
    change X ≡ 9+3*T [MOD phi T]
    rw [h1]
    exact Nat.add_mul_mod_self_left _ _ _

theorem ysq {t x y : ℕ} (hw : SFAWindow (3*t+1) x y) :
    y^2 ≡ x^2+1 [MOD phi (3^t)] := by
  have ht : 3^t%2=1 := by rw [Nat.pow_mod];norm_num
  obtain ⟨z,hz⟩ : ∃ z : ℕ, 3^t=2*z+1 := ⟨3^t/2,by omega⟩
  have he := hw.1
  rw [pow_succ' 3 (3*t),mul_comm 3 t,pow_mul 3 t 3,hz] at he
  have h1 : y^2=x^2+1+phi (3^t)*(3*z) := by
    rw [hz,phi]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    linear_combination he
  rw [h1]
  exact Nat.add_mul_mod_self_left _ _ _

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.leading
#print axioms HalfRuns.Terminal.end_shape
#print axioms HalfRuns.Terminal.Record.residue
#print axioms HalfRuns.Terminal.ysq
