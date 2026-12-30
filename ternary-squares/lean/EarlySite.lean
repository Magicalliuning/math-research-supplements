import EarlyRead

namespace HalfRuns
namespace Early
open Sharp Cross

theorem quotient_six {M Y : ℕ} (hp : 0<M) (hh : 2*(Y%M)<M)
    (hl : 11*M<2*Y) (hu : Y<7*M) : Y=Y%M+M*6 := by
  have ha := Nat.mod_add_div Y M
  have h1 : Y/M<7 := (Nat.div_lt_iff_lt_mul hp).mpr hu
  have h2 : 5<Y/M := by
    by_contra! hn
    have := Nat.mul_le_mul_left M hn
    omega
  rwa [show Y/M=6 by omega,eq_comm] at ha

/-- Two digits more than the known prefix of length 2*v-1 suffice. -/
theorem exact_site {X v : ℕ} (hv : 3≤v) (hx : 3 ∣ X)
    (hm : MirrorDigits (2*v-1) X) (hb : bit X v=0)
    (ha : 3^v≤9*(X%3^v)) (ha' : 6*(X%3^v)<3^v)
    (hk : 5*(3^v)^2≤3*km v X) (hk' : km v X<2*(3^v)^2) :
    Tune.AtSite (2*v) X := by
  let M := (3:ℕ)^(2*v-1)
  let T := (3:ℕ)^v
  let B := X%T
  let Y := X%3^(2*v+1)
  have hp : 0<M := by unfold M;positivity
  have hT : 0<T := by unfold T;positivity
  have h0 : 3^(2*v)=3*M := by
    have h1 := pow_succ' (3:ℕ) (2*v-1)
    rwa [Nat.sub_add_cancel (by omega : 1≤2*v)] at h1
  have hs : T^2=3*M := by unfold T;rw [← pow_mul,mul_comm v 2,h0]
  have he : Y=km v X+2*T*B := read_minus hx (fun i hi => hm i (by omega)) hb hk'
  have hmod : Y%M=X%M := Nat.mod_mod_of_dvd X (pow_dvd_pow 3 (by omega : 2*v-1≤2*v+1))
  have h1 : 2*(Y%M)<M := by rw [hmod]; exact hm _ le_rfl
  have h2 := Nat.mul_le_mul_left T ha
  have h3 := Nat.mul_lt_mul_of_pos_left ha' hT
  change T*T≤T*(9*B) at h2
  change T*(6*B)<T*T at h3
  rw [← pow_two,hs,show T*(9*B)=9*(T*B) by ring] at h2
  rw [← pow_two,hs,show T*(6*B)=6*(T*B) by ring] at h3
  rw [mul_assoc 2 T B] at he
  change 5*T^2≤3*km v X at hk
  change km v X<2*T^2 at hk'
  have hy := quotient_six hp h1 (by omega) (by omega)
  rw [hmod,show M*6=3^(2*v)*2 by rw [h0];ring] at hy
  have h4 : X%M<M := Nat.mod_lt _ hp
  have h5 : MirrorDigits (2*v) (X%M) :=
    Inverse.fill_zeros (Tune.mirror_mod (Nat.mod_mod X M) hm) h4 (2*v)
  refine (Tune.marked (by omega : X%M<3^(2*v)) h5).pull ?_
  show Y=(X%M+3^(2*v)*2)%3^(2*v+1)
  rw [← hy]
  exact (Nat.mod_eq_of_lt (by unfold Y;exact Nat.mod_lt _ (by positivity))).symm

end Early
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Early.quotient_six
#print axioms HalfRuns.Early.exact_site
