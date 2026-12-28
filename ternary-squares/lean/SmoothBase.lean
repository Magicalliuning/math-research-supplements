import SmoothVal

namespace HalfRuns
namespace Tune

/-- T is 3^h, A is 5^(r+2), J is 11^(s+2).
The actual factors are A*d and 4*J*e. -/
structure Base (T A J d e : ℕ) : Prop where
  large : 59049≤T
  apos : 0<A
  jpos : 0<J
  neg : 4*J*d+1=T
  pos : 2*A*e=T+1
  cop : (A*d).Coprime (J*e)
  parity : (A*d)%4=2
  odd : (J*e)%2=1
  five : 5 ∣ A*d
  seven : ¬7 ∣ A*d

theorem base_exists (r s : ℕ) :
    ∃ d e : ℕ, Base (3^(height r s)) (5^(r+2)) (11^(s+2)) d e := by
  let H := 3^(height r s)
  let A := 5^(r+2)
  let J := 11^(s+2)
  have ht : H%16=9 := residue_sixteen r s
  have ht' : 59049≤H := Nat.pow_le_pow_right (by decide : 0<3) (height_ten r s)
  obtain ⟨h1,h2⟩ := vfive r s
  obtain ⟨h3,h4⟩ := veleven r s
  have h5 : 2*A ∣ H+1 := ((show Nat.Coprime 2 5 by decide).pow_right (r+2)).mul_dvd_of_dvd_of_dvd
    (by omega : 2 ∣ H+1) h1
  have h6 : 4*J ∣ H-1 := ((show Nat.Coprime 4 11 by decide).pow_right (s+2)).mul_dvd_of_dvd_of_dvd
    (by omega : 4 ∣ H-1) h3
  obtain ⟨d,hd⟩ := h6
  obtain ⟨e,he⟩ := h5
  have had : A.Coprime e := by
    have h : ¬5 ∣ e := by
      rintro ⟨u,hu⟩
      apply h2
      change 5^(r+2+1) ∣ H+1
      rw [he,hu,pow_succ 5 (r+2)]
      exact ⟨2*u,by unfold A;ring⟩
    exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).pow_left _
  have hjd : J.Coprime d := by
    have h : ¬11 ∣ d := by
      rintro ⟨u,hu⟩
      apply h4
      change 11^(s+2+1) ∣ H-1
      rw [hd,hu,pow_succ 11 (s+2)]
      exact ⟨4*u,by unfold J;ring⟩
    exact ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr h).pow_left _
  have haj : A.Coprime J := (show Nat.Coprime 5 11 by decide).pow _ _
  have hde : d.Coprime e := by
    have hh1 : d ∣ 2*J*d := dvd_mul_left _ _
    have hh2 : e ∣ A*e := dvd_mul_left _ _
    have hv : 2*J*d+1=A*e := by
      rw [mul_assoc 4] at hd
      rw [mul_assoc 2] at he
      rw [mul_assoc 2]
      omega
    have hh3 : d.gcd e ∣ 2*J*d := (Nat.gcd_dvd_left d e).trans hh1
    have hh4 : d.gcd e ∣ A*e := (Nat.gcd_dvd_right d e).trans hh2
    rw [← hv] at hh4
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hh3).mp hh4)
  have ho : A%2=1 := by unfold A; rw [Nat.pow_mod]; norm_num
  have hj : J%2=1 := by unfold J; rw [Nat.pow_mod]; norm_num
  have hd4 : d%4=2 := by
    rw [mul_assoc 4] at hd
    have h : J*d%4=2 := by omega
    rw [Nat.mul_mod] at h
    rcases show J%4=1 ∨ J%4=3 by omega with hu|hu <;> rw [hu] at h <;> omega
  have hpar : A*d%4=2 := by
    rw [Nat.mul_mod,hd4]
    omega
  have hodd : J*e%2=1 := by
    rw [Nat.mul_mod,hj,one_mul,Nat.mod_mod]
    rw [mul_assoc 2] at he
    have hv : A*e%2=1 := by omega
    rwa [Nat.mul_mod,ho,one_mul,Nat.mod_mod] at hv
  have h7 : ¬ 7 ∣ A*d := by
    intro hh
    rcases (show Nat.Prime 7 by decide).dvd_mul.mp hh with h|h
    · exact (by decide : ¬7 ∣ 5) ((show Nat.Prime 7 by decide).dvd_of_dvd_pow h)
    · apply residue_seven r s
      change 7 ∣ H-1
      rw [hd]
      exact dvd_mul_of_dvd_right h _
  exact ⟨d,e,ht',by positivity,by positivity,by change 4*J*d+1=H;omega,he.symm,
    (haj.mul_right had).mul_left (hjd.symm.mul_right hde),hpar,hodd,
    dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega : r+2≠0)) _,h7⟩

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.base_exists
