import PacketSign

namespace HalfRuns
namespace Grow

theorem close_large {H a : ℕ} (hH : 9≤H) (h : Close H a) : H^51<a := by
  have h1 := Nat.mul_le_mul_right (H^51) hH
  have h2 := h.2.1
  omega

theorem close_quot {H a c : ℕ} (hH : 20≤H) (ha : Close H a)
    (hc : Close (H^2) (a*c)) : H^51<c := by
  by_contra! hh
  have h1 := Nat.mul_le_mul_left a hh
  have h2 := Nat.mul_le_mul_right (H^51) ha.2.2.le
  have h3 := hc.2.1
  rw [pow_right_comm H 2 51] at h3
  have h4 : H+14≤H^2 := by nlinarith
  have h5 := Nat.mul_le_mul_right ((H^51)^2) h4
  nlinarith only [h1,h2,h3,h5]

theorem split_plus {H a b c d : ℕ} (hH : 1<H)
    (hi : (H-1)*a*b+1=H^105)
    (hj : (H^2-1)*(a*c)*(b*d)+1=(H^2)^105) :
    (H+1)*c*d=H^105+1 := by
  have hh : 0<H^105-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) hH)
  apply Nat.eq_of_mul_eq_mul_left hh
  have h1 : H^105-1=(H-1)*a*b := by omega
  have h2 : H^2-1=(H-1)*(H+1) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : H≠0)
    rw [ht,Nat.succ_sub_one,Nat.succ_eq_add_one]
    have h3 : (t+1)^2=t*(t+1+1)+1 := by ring
    omega
  rw [h2,pow_right_comm H 2 105] at hj
  rw [h1]
  have h3 : (H-1)*a*b*(H^105+1)+1=(H^105)^2 := by
    conv_rhs => rw [← hi]
    rw [← hi]
    ring
  nlinarith only [hj,h3]

structure Parts (H A B a b c d : ℕ) : Prop where
  ac : A=a*c
  bd : B=b*d
  ap : H^51<a
  bp : H^51<b
  cp : H^51<c
  dp : H^51<d
  minus : (H-1)*a*b+1=H^105
  plus : (H+1)*c*d=H^105+1

theorem parts_exist {h A B : ℕ} (hh : 3≤h) (sq : Split ((3^h)^2) A B) :
    ∃ a b c d : ℕ, Parts (3^h) A B a b c d := by
  have ht : 20≤3^h := le_trans (by decide : 20≤3^3)
    (Nat.pow_le_pow_right (by decide : 0<3) hh)
  obtain ⟨a,b,sp⟩ := make_split (by omega : 2≤h)
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := half_dvd sp sq
  subst A B
  exact ⟨a,b,c,d,rfl,rfl,close_large (by omega) sp.pa,close_large (by omega) sp.qb,
    close_quot ht sp.pa sq.pa,close_quot ht sp.qb sq.qb,sp.ident,split_plus (by omega) sp.ident sq.ident⟩

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.close_large
#print axioms HalfRuns.Grow.close_quot
#print axioms HalfRuns.Grow.split_plus
#print axioms HalfRuns.Grow.parts_exist
