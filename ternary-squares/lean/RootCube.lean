import ThreeBlock

namespace HalfRuns
namespace Tail

theorem square_saving {a b m v : ℕ} (ha : 3^v ∣ a) (hb : 3^v ∣ b)
    (h : a ≡ b [MOD 3^m] ∨ 3^m ∣ a+b) : a^2 ≡ b^2 [MOD 3^(m+v)] := by
  have hd : ((3:ℤ)^m*(3:ℤ)^v) ∣ ((b:ℤ)-a)*((b:ℤ)+a) := by
    rcases h with h|h
    · rw [Nat.modEq_iff_dvd] at h
      push_cast at h
      exact mul_dvd_mul h (by exact_mod_cast dvd_add hb ha)
    · rw [mul_comm ((3:ℤ)^m)]
      rw [add_comm] at h
      exact mul_dvd_mul (dvd_sub (by exact_mod_cast hb) (by exact_mod_cast ha))
        (by exact_mod_cast h)
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [pow_add,show (b:ℤ)^2-a^2=((b:ℤ)-a)*((b:ℤ)+a) by ring]
  exact hd

/-- A root agreement of only 3t+1-v trits suffices when both roots are
divisible by 3^v. Either sign is permitted. -/
theorem saved_root {x d t v m : ℕ} (ht : 0<t) (hv : 0<v) (hm : 3*t+1≤m+v)
    (hx : 3^v ∣ x) (hd : 3^v ∣ d) (h0 : 0<d) (hd' : d<3^t)
    (h : (3^t-1)*x ≡ d [MOD 3^m] ∨ 3^m ∣ (3^t-1)*x+d) :
    ¬MirrorDigits (3*t+1) (x^2) := by
  have he := square_saving (dvd_mul_of_dvd_right hx _) hd h
  rw [mul_pow] at he
  have h3 : 3 ∣ x^2 := dvd_pow ((dvd_pow_self 3 hv.ne').trans hx) (by decide)
  intro hg
  exact three_forbidden ht h3 hg (by positivity : 0<d^2)
    (Nat.pow_le_pow_left (by omega) _) (he.of_dvd (pow_dvd_pow _ hm))

theorem repeated_three {x d t : ℕ} (ht : 0<t) (hx : 3 ∣ x) (h0 : 0<d) (hd : d<3^t)
    (h : x ≡ d*(1+3^t+(3^t)^2) [MOD 3^(3*t)]) :
    ¬MirrorDigits (3*t+1) (x^2) := by
  have h3 := h.of_dvd (dvd_pow_self 3 (by omega : 3*t≠0))
  have hj : 3 ∣ 3^t := dvd_pow_self _ ht.ne'
  have hd3 : 3 ∣ d := by
    have h1 := Nat.modEq_zero_iff_dvd.mpr hj
    have h2 : 1+3^t+(3^t)^2 ≡ 1 [MOD 3] := by
      simpa using (h1.add_left 1).add (h1.pow 2)
    exact Nat.modEq_zero_iff_dvd.mp
      ((by simpa using (h2.mul_left d).symm : d ≡ d*(1+3^t+(3^t)^2) [MOD 3]).trans
      (h3.symm.trans (Nat.modEq_zero_iff_dvd.mpr hx)))
  apply saved_root (v:=1) (m:=3*t) ht (by decide) (by omega) (by simpa) (by simpa) h0 hd
  right
  apply Nat.modEq_zero_iff_dvd.mp
  apply ((h.mul_left (3^t-1)).add_right d).trans
  have h2 : (3^t-1)*(d*(1+3^t+(3^t)^2))+d = d*3^(3*t) := by
    rw [mul_comm 3 t,pow_mul]
    generalize 3^t=T at *
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T≠0)
    rw [hu,Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  rw [h2]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

/-- A nonzero threefold repeated root block, without any condition at
the next place, supplies a genuine first violation in the square. -/
theorem cube_first {L x y d t : ℕ} (hw : SFAWindow L x y) (ht : 0<t) (hl : 3*t+1≤L)
    (h0 : 0<d) (hd : d<3^t) (h : x ≡ d*(1+3^t+(3^t)^2) [MOD 3^(3*t)]) :
    SFAFirst L (x^2) := by
  have h3 : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow
    ((by decide : 3 ∣ 9).trans (window_bottom (by omega) hw))
  apply window_first hw
  exact fun hg => repeated_three ht h3 h0 hd h (fun i hi => hg i (by omega))

end Tail
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tail.square_saving
#print axioms HalfRuns.Tail.saved_root
#print axioms HalfRuns.Tail.repeated_three
#print axioms HalfRuns.Tail.cube_first
