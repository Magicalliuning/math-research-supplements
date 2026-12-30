import TerminalSeventy

namespace HalfRuns
namespace Terminal

/-- A divisor of M splitting across A and B splits exactly into
the two gcd's, provided M has no common factor with A+B. -/
theorem divide_pair {M A B : ℕ} (h : M ∣ A*B)
    (hg : ∀ k : ℕ, k ∣ M → k ∣ A+B → k ∣ 1) :
    ∃ d e : ℕ, M=d*e ∧ d ∣ A ∧ e ∣ B ∧ d.Coprime e := by
  let d := Nat.gcd M A
  let e := Nat.gcd M B
  have h1 : d ∣ M := Nat.gcd_dvd_left _ _
  have h2 : e ∣ M := Nat.gcd_dvd_left _ _
  have h3 : d ∣ A := Nat.gcd_dvd_right _ _
  have h4 : e ∣ B := Nat.gcd_dvd_right _ _
  have h5 : Nat.Coprime d e := by
    have ha := Nat.gcd_dvd_left d e
    have hb := Nat.gcd_dvd_right d e
    exact Nat.eq_one_of_dvd_one (hg _ (ha.trans h1) (dvd_add (ha.trans h3) (hb.trans h4)))
  have h6 : M ∣ d*B := by
    have hh := Nat.dvd_gcd (dvd_mul_right M B) h
    rwa [Nat.gcd_mul_right] at hh
  have h7 : M ∣ d*e := by
    have hh := Nat.dvd_gcd (dvd_mul_left M d) h6
    rwa [Nat.gcd_mul_left] at hh
  exact ⟨d,e,Nat.dvd_antisymm h7 (h5.mul_dvd_of_dvd_of_dvd h1 h2),h3,h4,h5⟩

theorem prim {W T k : ℕ} (ht : T%12=3) (hw : W^2=3*T*(T+1)^2)
    (hm : k ∣ phi T) (ha : k ∣ 2*W) : k ∣ 1 := by
  have h0 : phi T%12=1 := by
    rw [phi,Nat.add_mod,Nat.add_mod (T^2),Nat.pow_mod,ht]
  have h1 : k ∣ 4*W^2*T := by
    rw [show 4*W^2*T=2*W*(2*W*T) by ring]
    exact dvd_mul_of_dvd_left ha _
  have h2 : k ∣ 12*phi T^2+12 := by
    rw [show 12*phi T^2+12=4*W^2*T+24*phi T by rw [hw,phi];ring]
    exact dvd_add h1 (dvd_mul_of_dvd_right hm _)
  have h3 : k ∣ 12 := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_right (show k ∣ phi T^2 by rw [pow_two];exact dvd_mul_of_dvd_left hm _) 12)).mpr h2
  have h4 : phi T=12*(phi T/12)+1 := by omega
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h3 (phi T/12))).mpr (h4 ▸ hm)

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.divide_pair
#print axioms HalfRuns.Terminal.prim
