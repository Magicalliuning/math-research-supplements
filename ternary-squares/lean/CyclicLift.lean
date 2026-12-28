import CyclicQR

namespace HalfRuns
namespace Cyclic

theorem pow27 (a : ℕ) : 27^a ≡ 1+26*a [MOD 169] := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    apply (ih.mul_right 27).trans
    change (1+26*a)*27%169=(1+26*(a+1))%169
    omega

theorem force_y {t u x y z : ℕ} (hp : Pair t u x y)
    (hd : 39 ∣ u) (hc : Nat.Coprime t u) (hz : 3^t ≡ z [MOD 169]) :
    9*z^2 ≡ 4*(z+1) [MOD 169] := by
  have hm : 169 ∣ R u := r_divisor hd (by decide)
  have hy := (at13 hp (by omega) hc).2
  have h2 : y^2 ≡ 0 [MOD 169] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd hy 2)
  have h3 := (clear hp hm hz).2
  have h4 := (h2.mul_left (z+1)).add_right (9*z^2)
  rw [mul_zero,zero_add] at h4
  exact h4.symm.trans h3

theorem two_lifts {t u x y : ℕ} (hp : Pair t u x y) (hd : 39 ∣ u)
    (hc : Nat.Coprime t u) : t%39=25 ∨ t%39=29 := by
  have hn : ¬3 ∣ t := by
    intro hl
    have h := Nat.dvd_gcd hl (by omega : 3 ∣ u)
    rw [hc.gcd_eq_one] at h
    omega
  let a := t/3
  have h0 : t=3*a+1 ∨ t=3*a+2 := by unfold a;omega
  rcases h0 with h|h
  · have hz : 3^t ≡ 3*(1+26*a) [MOD 169] := by
      rw [h,pow_succ',pow_mul]
      exact (pow27 a).mul_left 3
    have he := force_y hp hd hc hz
    ring_nf at he
    unfold Nat.ModEq at he
    left
    omega
  · have hz : 3^t ≡ 9*(1+26*a) [MOD 169] := by
      rw [h,pow_add,pow_mul,mul_comm]
      exact (pow27 a).mul_left 9
    have he := force_y hp hd hc hz
    ring_nf at he
    unfold Nat.ModEq at he
    right
    omega

/-- Lifting the forced zero of y^2 modulo 13 to 169 leaves two
classes. Both fail the same square test, modulo 313. -/
theorem no_39 {t u x y : ℕ} (hp : Pair t u x y) (hc : Nat.Coprime t u) : ¬39 ∣ u := by
  intro hd
  rcases two_lifts hp hd hc with h|h
  · exact exclude (m:=313) (c:=3) (v:=56) hp hd h (by decide) (by decide) (by decide) (by norm_num)
  · exact exclude (m:=313) (c:=3) (v:=74) hp hd h (by decide) (by decide) (by decide) (by norm_num)

theorem reduced_gcd {t u d : ℕ} (hc : Nat.Coprime t u) (hd : d ∣ u) :
    Nat.gcd (t%d) d=1 := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  apply Nat.eq_one_of_dvd_one
  have hv := Nat.dvd_gcd (Nat.gcd_dvd_left t d) ((Nat.gcd_dvd_right t d).trans hd)
  rwa [hc.gcd_eq_one] at hv

end Cyclic
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cyclic.pow27
#print axioms HalfRuns.Cyclic.force_y
#print axioms HalfRuns.Cyclic.two_lifts
#print axioms HalfRuns.Cyclic.no_39
#print axioms HalfRuns.Cyclic.reduced_gcd
