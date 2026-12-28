import CrossTrit

namespace HalfRuns
namespace Inverse
open Cross

structure Param (t u a q : ℕ) : Prop where
  three : 3≤t
  gap : 3*t<2*u
  upper : u<2*t
  lo : 2≤a
  hi : a+2≤u
  eq : a*t=u*q+1

theorem choose {t u : ℕ} (ht : 3≤t) (hu : 3*t<2*u) (hr : u<2*t)
    (hc : Nat.Coprime t u) : ∃ a q : ℕ, Param t u a q := by
  obtain ⟨a,ha,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have h1 : 2≤a := by
    by_contra! h
    interval_cases a
    · rw [mul_zero,Nat.zero_mod] at he;omega
    · rw [mul_one,Nat.mod_eq_of_lt (by omega : t<u)] at he;omega
  have h2 : a+2≤u := by
    by_contra! h
    have hv : t*a+t=t*u := by rw [← Nat.mul_succ,show a.succ=u by omega]
    have h0 := congrArg (fun x => x%u) hv
    change (t*a+t)%u=t*u%u at h0
    rw [Nat.add_mod,he,Nat.mod_eq_of_lt (by omega : t<u),
      Nat.mod_eq_of_lt (by omega : 1+t<u),Nat.mul_mod_left] at h0
    omega
  refine ⟨a,t*a/u,ht,hu,hr,h1,h2,?_⟩
  have h := Nat.div_add_mod (t*a) u
  rw [he] at h
  rw [mul_comm a t,h]

def arg (u a i : ℕ) := 2*u+a*i-(a+2)
def level (u a i : ℕ) := arg u a i/u
def code (u a i : ℕ) := (level u a i+head 1 i+one (2*u+1) i)%2

theorem Param.inc {t u a q i : ℕ} (p : Param t u a q) :
    arg u a (i+t)=arg u a i+1+u*q ∧ arg u a (i+u)=arg u a i+u*a := by
  have ha := p.hi
  have he := p.eq
  unfold arg
  rw [mul_add,mul_add,mul_comm a u]
  omega

theorem Param.carry {t u a q i : ℕ} (p : Param t u a q) (hi : i≤2*t) :
    u ∣ arg u a i+1 ↔ i=t+1 := by
  have ha := p.hi
  have he := p.eq
  have ht := p.three
  have hu := p.gap
  have h1 : a*t ≡ 1 [MOD u] := by
    rw [he,add_comm, Nat.ModEq,Nat.add_mul_mod_self_left]
  constructor
  · intro h
    have hm := (Nat.modEq_zero_iff_dvd.mpr h).add_right (a+1)
    rw [show arg u a i+1+(a+1)=a*i+u*2 by unfold arg;omega,zero_add] at hm
    have h2 : a*i ≡ a+1 [MOD u] := by
      rw [Nat.ModEq,Nat.add_mul_mod_self_left] at hm
      exact hm
    have h3 : a*i ≡ a*(t+1) [MOD u] := by
      rw [mul_add,mul_one,add_comm (a*t)]
      exact h2.trans (h1.add_left a).symm
    have h4 := h3.mul_left t
    rw [← mul_assoc,← mul_assoc,mul_comm t a] at h4
    have h5 := ((h1.mul_right i).symm.trans h4).trans (h1.mul_right (t+1))
    rw [one_mul,one_mul,Nat.ModEq,Nat.mod_eq_of_lt (by omega : t+1<u)] at h5
    by_cases hv : i<u
    · rwa [Nat.mod_eq_of_lt hv] at h5
    rw [Nat.mod_eq_sub_mod (by omega : u≤i),Nat.mod_eq_of_lt (by omega : i-u<u)] at h5
    omega
  · rintro rfl
    have h2 : arg u a (t+1)+1=u*(2+q) := by
      unfold arg
      rw [mul_add,mul_one,mul_add]
      omega
    rw [h2]
    exact dvd_mul_right _ _

theorem div_step {v u : ℕ} (hu : 0<u) :
    (v+1)/u=v/u+(if u ∣ v+1 then 1 else 0) := by
  have h0 := Nat.mod_lt v hu
  have h1 : v+1=v%u+1+u*(v/u) := by have := Nat.mod_add_div v u;omega
  have h2 : u ∣ v+1 ↔ v%u+1=u := by
    rw [← Nat.modEq_zero_iff_dvd,Nat.ModEq,Nat.zero_mod,h1,Nat.add_mul_mod_self_left]
    rcases lt_or_eq_of_le (show v%u+1≤u by omega) with h|h
    · rw [Nat.mod_eq_of_lt h];omega
    · rw [h,Nat.mod_self];simp
  simp only [h2]
  conv_lhs => rw [h1,Nat.add_mul_div_left _ _ hu]
  split
  · rename_i h
    rw [h,Nat.div_self hu,add_comm]
  · rw [Nat.div_eq_of_lt (by omega : v%u+1<u),zero_add,add_zero]

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.choose
#print axioms HalfRuns.Inverse.Param.inc
#print axioms HalfRuns.Inverse.Param.carry
#print axioms HalfRuns.Inverse.div_step
