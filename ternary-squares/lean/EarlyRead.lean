import ForcedFace

namespace HalfRuns
namespace Early
open Cross Sharp

theorem peel {X v : ℕ} :
    X%3^(v+1)=X%3^v+3^v*bit X v := by
  have h := Nat.mod_add_div (X%(3^v*3)) (3^v)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at h
  rw [pow_succ,bit]
  exact h.symm

/-- Only the bottom v digits and digit v are used. -/
theorem read_minus {X v : ℕ} (hx : 3 ∣ X) (hm : MirrorDigits v X)
    (hb : bit X v=0) (hk : km v X<2*(3^v)^2) :
    X%3^(2*v+1)=km v X+2*3^v*(X%3^v) := by
  let T := (3:ℕ)^v
  have ht : 1≤T := by unfold T;exact Nat.succ_le_of_lt (by positivity)
  have hs : 3^(2*v+1)=3*T^2 := by rw [pow_succ',mul_comm 2 v,pow_mul]
  have ha : X ≡ X%3^v [MOD 3*T] := by
    have hh := peel (X:=X) (v:=v)
    rw [hb,mul_zero,add_zero,pow_succ'] at hh
    exact hh.trans (Nat.mod_eq_of_lt (lt_of_lt_of_le
      (Nat.mod_lt X (show 0<T by omega)) (by omega : T≤3*T))).symm
  have h1 : 2*T*X ≡ 2*T*(X%3^v) [MOD 3*T^2] := by
    have hh := ha.mul_left' T
    rw [show T*(3*T)=3*T^2 by ring] at hh
    simpa only [mul_assoc] using hh.mul_left 2
  have h2 : km v X ≡ (T-1)^2*X [MOD 3*T^2] := by
    rw [← hs]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega : 2*v+1≤3*v+1))
  have h3 : (T-1)^2*X+2*T*X ≡ X [MOD 3*T^2] := by
    obtain ⟨m,rfl⟩ := hx
    have he : (T-1)^2*(3*m)+2*T*(3*m)=3*m+3*T^2*m := by
      obtain ⟨a,ha'⟩ := Nat.exists_eq_add_of_le ht
      rw [ha',Nat.add_sub_cancel_left]
      ring
    rw [he]
    exact Nat.add_mul_mod_self_left _ _ _
  have hg := (h2.add h1.symm).trans h3
  have h4 : 2*(X%3^v)<T := hm v le_rfl
  have h5 := Nat.mul_lt_mul_of_pos_left h4 (show 0<T by omega)
  rw [show T*(2*(X%3^v))=2*T*(X%3^v) by ring,← pow_two] at h5
  change km v X<2*T^2 at hk
  rw [hs]
  exact (Eq.trans (Nat.mod_eq_of_lt (by omega :
    km v X+2*T*(X%3^v)<3*T^2)).symm hg).symm

theorem early_minus {X v : ℕ} (hx : 3 ∣ X)
    (hb : bit X v=0) (hk : km v X<2*(3^v)^2) (hl : 3*(3^v)^2≤2*km v X) :
    ¬MirrorDigits (2*v+1) X := by
  intro hm
  have h := hm (2*v+1) le_rfl
  rw [read_minus hx (fun i hi => hm i (by omega)) hb hk,pow_succ',mul_comm 2 v,pow_mul] at h
  omega

end Early
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Early.peel
#print axioms HalfRuns.Early.read_minus
#print axioms HalfRuns.Early.early_minus
