import CrossOnly

namespace HalfRuns
namespace Inverse
open Cross Sharp

theorem near_bit {A J C t i : ℕ} (_ht : 3≤t) (hi : i<t) (ha : A%27=9)
    (hm : MirrorDigits t A) (hj : J+5=A) (hc : C+8=A) : bit J i≤1 ∧ bit C i≤1 := by
  by_cases h : 3≤i
  · rw [beyond (U:=J) (V:=A) (by omega) h,beyond (U:=C) (V:=A) (by omega) h]
    exact ⟨mirror_iff.mp hm _ hi,mirror_iff.mp hm _ hi⟩
  · interval_cases i <;> norm_num [bit] <;> omega

theorem fixed {X t s : ℕ} (ht : 3≤t) (hx : X%27=9) (hm : MirrorDigits (3*t+1) X)
    (hs : s≤1) (h : Law t X s 1) :
    let A := X%3^t
    let B := block X t t
    let C := block X (t+t) t
    let D := block X (t+t+t) 1
    C+8=A ∧ D+s=1 ∧ (s=0 ∧ B+5=A ∨ s=1 ∧ 2*B+2*A=3^t+9) := by
  let A := X%3^t
  let B := block X t t
  let C := block X (t+t) t
  let D := block X (t+t+t) 1
  have f : Face t 2 A B C D := fixed_face ht hx hm
  have ha : A%27=9 := (Nat.mod_mod_of_dvd X (pow_dvd_pow 3 ht)).trans hx
  have hJ : ∃ J : ℕ, (s=0 ∧ J=B ∨ s=1 ∧ 2*J+2*B+1=3^t) ∧ Face t 2 A J C D := by
    interval_cases s
    · exact ⟨B,Or.inl ⟨rfl,rfl⟩,f⟩
    · obtain ⟨J,h1,h2⟩ := f.flip
      exact ⟨J,Or.inr ⟨rfl,h1⟩,h2⟩
  obtain ⟨J,hj,g⟩ := hJ
  obtain ⟨b,hb,_,h0,hv⟩ := model (J:=A-5) (C:=A-8) ha (by omega) (Or.inr (by omega))
  have hb' : b=1 := by by_contra hn;have := h0 (by omega);omega
  subst b
  have h1 : ∀ i<t, bit J i=bit (A-5) i ∧ bit C i=bit (A-8) i := by
    intro i hi
    have hm0 : (bit X (i+t)+bit J i+s)%2=0 := by
      rw [add_comm i t,← block_bit (t:=t) hi]
      change (bit B i+bit J i+s)%2=0
      rcases hj with ⟨h2,h3⟩|⟨h2,h3⟩
      · rw [h3,h2];omega
      · have hh := complement_bit h3 f.mb hi
        omega
    have h2 := h i (by omega)
    have h3 := h (i+t) (by omega)
    rw [one,if_neg (by omega),add_zero] at h2
    rw [head,if_neg (by omega),if_neg (by omega),zero_add,
      show one (t+1) (i+t)=one 1 i by unfold one;split_ifs<;>omega] at h3
    have h4 : bit A i=bit X i := low_bit hi
    have h5 : bit C i=bit X (i+t+t) := by rw [show i+t+t=t+t+i by omega]; exact block_bit hi
    have h6 := hv i
    have h7 : bit J i≤1 := mirror_iff.mp g.mb _ hi
    have h8 : bit C i≤1 := mirror_iff.mp f.mc _ hi
    have h9 := near_bit (J:=A-5) (C:=A-8) ht hi ha f.ma (by omega) (by omega)
    omega
  have h2 := equal_mod (k:=t) (fun i hi => (h1 i hi).1)
  have h3 := equal_mod (k:=t) (fun i hi => (h1 i hi).2)
  have ht0 := f.a
  have ht1 := g.b
  have ht2 := f.c
  rw [Nat.mod_eq_of_lt (by omega : J<3^t),Nat.mod_eq_of_lt (by omega : A-5<3^t)] at h2
  rw [Nat.mod_eq_of_lt (by omega : C<3^t),Nat.mod_eq_of_lt (by omega : A-8<3^t)] at h3
  have hh := h (t+t) (by omega)
  rw [head,if_neg (by omega),if_neg (by omega),one,if_neg (by omega)] at hh
  have h4 : bit X (t+t)=C%3 := (block_bit (s:=t+t) (t:=t) (X:=X) (i:=0) (by omega)).symm.trans (by simp [bit,C])
  have h5 : bit X (t+t+t)=D := rfl
  have h6 := f.d
  change C+8=A ∧ D+s=1 ∧ (s=0 ∧ B+5=A ∨ s=1 ∧ 2*B+2*A=3^t+9)
  omega

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.near_bit
#print axioms HalfRuns.Inverse.fixed
