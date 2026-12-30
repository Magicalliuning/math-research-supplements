import BackFlat

namespace HalfRuns
namespace Back
open Cross Inverse

structure Inv (k t a q : ℕ) : Prop where
  size : 3≤t
  pos : 0<a
  bound : a<t
  eq : a*k=t*q+1

def num (t a i : ℕ) := 2*t+a*i-(a+1)
def lev (t a i : ℕ) := num t a i/t

theorem pick {k t : ℕ} (ht : 3≤t) (hc : Nat.Coprime k t) : ∃ a q, Inv k t a q := by
  obtain ⟨a,ha,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have h0 : 0<a := by
    by_contra! hn
    rw [show a=0 by omega,mul_zero,Nat.zero_mod] at he
    omega
  have h1 := Nat.div_add_mod (k*a) t
  rw [he] at h1
  exact ⟨a,k*a/t,ht,h0,ha,by rw [mul_comm a k,h1]⟩

theorem Inv.only {k t a q i : ℕ} (f : Inv k t a q) (hi : i≤t) :
    t ∣ num t a i+1 ↔ i=1 := by
  have h1 := f.eq
  have h2 := f.bound
  have h0 := f.size
  constructor
  · intro hd
    have hh := (Nat.modEq_zero_iff_dvd.mpr hd).add_right a
    rw [show num t a i+1+a=a*i+t*2 by unfold num;omega,zero_add] at hh
    have h3 : a*i ≡ a [MOD t] := by
      rw [Nat.ModEq,Nat.add_mul_mod_self_left] at hh
      exact hh
    have h4 := h3.mul_left k
    rw [← mul_assoc,mul_comm k a,h1,add_mul,one_mul,mul_assoc] at h4
    rw [Nat.ModEq,add_comm,add_comm (t*q) 1,Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1<t)] at h4
    rcases lt_or_eq_of_le hi with h|h
    · rwa [Nat.mod_eq_of_lt h] at h4
    · rw [h,Nat.mod_self] at h4;omega
  · rintro rfl
    exact ⟨2,by unfold num;rw [mul_one];omega⟩

theorem Inv.model {k t a q : ℕ} (f : Inv k t a q) :
    Shift (lev t a) k t q ∧ Period (lev t a) t a ∧
      diff (lev t a) 1=1 ∧ lev t a 0=1 := by
  have h1 := f.eq
  have h2 := f.bound
  have h3 := f.pos
  have h0 := f.size
  have ht : 0<t := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have he : num t a (i+k)=num t a i+1+t*q := by unfold num;rw [mul_add];omega
    unfold lev
    rw [he,Nat.add_mul_div_left _ _ ht,div_step ht]
    simp only [f.only hi]
    unfold one
    split <;> omega
  · intro i _
    have he : num t a (i+t)=num t a i+t*a := by unfold num;rw [mul_add,mul_comm a t];omega
    unfold lev
    rw [he,Nat.add_mul_div_left _ _ ht]
    omega
  · have ha : lev t a 1=1 := Nat.div_eq_of_lt_le (by unfold num;rw [mul_one];omega)
      (by unfold num;rw [mul_one];omega)
    have hb : lev t a 2=2 := Nat.div_eq_of_lt_le (by unfold num;omega) (by unfold num;omega)
    rw [diff,ha,hb]
  · exact Nat.div_eq_of_lt_le (by unfold num;rw [mul_zero];omega) (by unfold num;rw [mul_zero];omega)

end Back
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Back.pick
#print axioms HalfRuns.Back.Inv.only
#print axioms HalfRuns.Back.Inv.model
