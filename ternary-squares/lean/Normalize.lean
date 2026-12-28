import SevenTable
import MixedSix

namespace HalfRuns
namespace Mixed

theorem norm_square {q M u R b m l β : ℤ}
    (hs : 2*R^2=u*(2*q^2*u+q*M-1)) (hm : m^2=β)
    (he : q*u+m*R-b=M*l) :
    2*b^2+β*u ≡ 4*q*u*b+2*(β-1)*q^2*u^2 [ZMOD M] := by
  have hb : b-q*u=m*R-M*l := by omega
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-β*u*q+4*m*R*l-2*M*l^2,?_⟩
  linear_combination -β*hs - 2*R^2*hm - 2*((b-q*u)+(m*R-M*l))*hb

theorem norm_linear {q M C c β u b : ℕ} (hq : 0<q)
    (he : 8*C+c ≡ 12*(q*b)+4*(β-1)*(q^2*u) [MOD q*M]) :
    ∃ s : ℕ, 8*(C%q)+c=q*s ∧
      8*(C/q)+s ≡ 12*b+4*(β-1)*q*u [MOD M] := by
  have hr : 12*(q*b)+4*(β-1)*(q^2*u)=q*(12*b+4*(β-1)*q*u) := by ring
  rw [hr] at he
  have h1 : C%q ≡ C [MOD q] := Nat.mod_mod _ _
  have h2 := ((h1.mul_left 8).add_right c).trans (he.of_dvd (dvd_mul_right q M))
  have h3 : q ∣ 8*(C%q)+c := Nat.modEq_zero_iff_dvd.mp
    (h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨s,hs⟩ := h3
  have h4 : 8*C+c=q*(8*(C/q)+s) := by
    linear_combination hs - 8*(Nat.mod_add_div C q)
  rw [h4] at he
  refine ⟨s,hs,?_⟩
  rw [Nat.modEq_iff_dvd] at he ⊢
  rw [Nat.cast_mul,Nat.cast_mul q,Nat.cast_mul q,← mul_sub] at he
  exact (mul_dvd_mul_iff_left (show (q:ℤ)≠0 by omega)).mp he

theorem pad {n v r u : ℕ} (hn : n=v+r)
    (hm : MirrorDigits n ((3^v)^2*u)) (hs : 2*((3^v)^2*u)<3^n) :
    MirrorDigits r u := by
  have hk : (3^v)^2=3^(2*v) := by rw [mul_comm 2 v,pow_mul]
  rw [hk] at hm hs
  intro t ht
  by_cases h : 2*v+t≤n
  · have h1 := Coupled.suffix (s:=2*v) (r:=t) (A:=3^(2*v)*u)
      (fun z hz => hm z (by omega))
    rw [Nat.mul_div_cancel_left _ (by positivity)] at h1
    exact h1 _ le_rfl
  · have h2 := Nat.pow_le_pow_right (by decide : 0<3) (by omega : n ≤ 2*v+t)
    rw [pow_add] at h2
    have h3 : 2*u<3^t := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3^(2*v))
      rw [← mul_assoc,mul_comm (3^(2*v)) 2,mul_assoc]
      exact lt_of_lt_of_le hs h2
    have := Nat.mod_le u (3^t)
    omega

/-- Each solution produces a simultaneous prefix path of length n-v,
including the true stopping condition if it stops early. -/
theorem normalized {n x y B C β c : ℕ} {m l : ℤ} (hn : 5≤n)
    (hs : SFAWindow n x y) (h : Legal n (x^2) (x*y) m B C l)
    (hβ : 1≤β) (hm : m^2=β) (hc : (c:ℤ)=m^2-8*l) :
    ∃ v r u b d a s : ℕ, 1≤v ∧ v<r ∧ MirrorDigits r u ∧ MirrorDigits r b ∧
      MirrorDigits r d ∧ ¬3 ∣ u ∧ Tree.Eqns β (3^v) s (3^r) u b d ∧
      u<3^r ∧ Tree.EndOK (3^v) (3^r) u ∧ a<3^v ∧ 8*a+c=3^v*s := by
  have hh := hs.2.1
  have hh' := hs.2.2
  have hx : 0<x := by
    by_contra! he
    rw [show x=0 by omega] at hh'
    have ht : 0<(3:ℕ)^n := by positivity
    simp at hh'
  obtain ⟨v,t,ht,ht3⟩ := valuation_three x hx
  have h3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow
    (show 3 ∣ x^2 by have := window_bottom (by omega) hs; omega)
  have hv : 1≤v := by
    by_contra! he
    rw [show v=0 by omega,pow_zero,one_mul] at ht
    exact ht3 (ht ▸ h3)
  let q := 3^v
  let u := t^2
  have hq : 0<q := by dsimp [q]; positivity
  have hu : ¬3 ∣ u := fun he => ht3 (Nat.prime_three.dvd_of_dvd_pow he)
  have hu0 : 0<u := Nat.pos_of_ne_zero (by intro he; apply hu; rw [he]; simp)
  have hA : x^2=q^2*u := by rw [ht,mul_pow]
  have hvn : 2*v<n := by
    by_contra! hle
    have h1 := Nat.pow_le_pow_right (by decide : 0<3) hle
    rw [mul_comm 2 v,pow_mul] at h1
    have h2 := Nat.le_mul_of_pos_right (q^2) hu0
    change 3^n ≤ q^2 at h1
    omega
  let r := n-v
  let M := 3^r
  have hnr : n=v+r := by dsimp [r]; omega
  have hT : 3^n=q*M := by rw [hnr,pow_add]
  have h1 : 2*q*u<M := by
    apply lt_of_mul_lt_mul_left _ hq.le
    rw [show q*(2*q*u)=2*(q^2*u) by ring,← hA,← hT]
    exact hh
  have h2 : M≤3*q*u := by
    apply le_of_mul_le_mul_left _ hq
    rw [show q*(3*q*u)=3*(q^2*u) by ring,← hA,← hT]
    exact hh'
  have hY : 2*y^2+1=2*q^2*u+q*M := by
    rw [hs.1,hA,hT,mul_assoc]
  have hp := Tree.seven_stop (u:=u) ⟨t,rfl⟩ hY h1 h2
  have hb := h.second
  have hd := h.third
  have hxv : x=q*t := ht
  rw [hA,hxv,show (3:ℤ)^n=((q*M:ℕ):ℤ) by exact_mod_cast hT] at hb
  push_cast at hb
  have hB : q ∣ B := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(q:ℤ)*u+m*t*y-(M:ℤ)*l,?_⟩
    linear_combination -hb
  obtain ⟨b,hb'⟩ := hB
  rw [hb',Nat.cast_mul] at hb
  have hb2 : (q:ℤ)*u+m*(t*y)-b=M*l := by
    apply mul_left_cancel₀ (show (q:ℤ)≠0 by omega)
    linear_combination hb
  have hY' : 2*(y:ℤ)^2+1=2*(q:ℤ)^2*u+q*M := by exact_mod_cast hY
  have hu' : (u:ℤ)=(t:ℤ)^2 := by exact_mod_cast (show u=t^2 from rfl)
  have hR : 2*((t:ℤ)*y)^2=(u:ℤ)*(2*(q:ℤ)^2*u+q*M-1) := by
    linear_combination (u:ℤ)*hY' - 2*(y:ℤ)^2*hu'
  have hEq := norm_square hR hm hb2
  have hEq' : 2*b^2+β*u ≡ 4*q*u*b+2*(β-1)*q^2*u^2 [MOD M] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [Nat.cast_add,Nat.cast_mul (2*(β-1)*q^2),Nat.cast_mul (2*(β-1)),Nat.cast_mul 2,
      Nat.cast_sub hβ]
    push_cast
    exact hEq.dvd
  have hlin : 8*C+c ≡ 12*(q*b)+4*(β-1)*(q^2*u) [MOD q*M] := by
    apply Nat.modEq_iff_dvd.mpr
    rw [← hT,← hA,← hb',Nat.cast_add,Nat.cast_mul (4*(β-1)),Nat.cast_mul 4,Nat.cast_sub hβ]
    push_cast
    push_cast at hd
    rw [hc,← hm]
    convert hd.dvd using 1
    ring
  obtain ⟨s,hs',hs''⟩ := norm_linear hq hlin
  have ha := h.hA
  rw [hA] at ha hh
  have hb0 := h.hB
  rw [hb',hnr] at hb0
  have hb1 := Coupled.suffix (s:=v) (r:=r) hb0
  rw [Nat.mul_div_cancel_left _ hq] at hb1
  have hcd := h.hC
  rw [hnr] at hcd
  have hsize : u<M := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity : 0<2*q)) h1
  exact ⟨v,r,u,b,C/q,C%q,s,hv,by omega,pad hnr ha hh,hb1,
    Coupled.suffix (s:=v) (r:=r) hcd,hu,⟨hEq',hs''⟩,hsize,hp,Nat.mod_lt _ hq,hs'⟩

end Mixed
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Mixed.norm_square
#print axioms HalfRuns.Mixed.norm_linear
#print axioms HalfRuns.Mixed.pad
#print axioms HalfRuns.Mixed.normalized
