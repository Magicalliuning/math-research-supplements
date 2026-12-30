import InverseExact

namespace HalfRuns
namespace Inverse
open Cross Sharp

/-- The negative multiplier is a unit. One unprescribed trit below
position 2v already permits the entire interval used in this proof. -/
theorem prescribe_k {v : ℕ} (hv : 3≤v) (X : ℕ) :
    ∃ Z : ℕ, Z ≡ X [MOD 3^(2*v-1)] ∧
      5*(3^v)^2≤3*km v Z ∧ km v Z<2*(3^v)^2 := by
  let n := 2*v-1
  let M := (3:ℕ)^n
  let P := (3:ℕ)^(3*v+1)
  let A := (3^v-1:ℕ)^2
  have hs : (3^v)^2=3*M := by
    rw [← pow_mul,show v*2=n+1 by unfold n;omega,pow_succ']
  have hm : M ∣ P := pow_dvd_pow 3 (by unfold n;omega : n≤3*v+1)
  have h1 : 1<P := by
    have h2 := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤3*v+1 by omega)
    exact lt_of_lt_of_le (by decide : 1<3^1) h2
  have h2 : 2*(3^v)^2<P := by
    have h3 := Nat.pow_le_pow_right (by decide : 0<3) (show v*2+1≤3*v+1 by omega)
    rw [pow_succ,pow_mul] at h3
    change 2*(3^v)^2<3^(3*v+1)
    have : 0<(3^v)^2 := by positivity
    omega
  have h0 : Nat.Coprime (3^v-1) 3 := by
    have h3 : 3 ∣ 3^v := dvd_pow_self _ (by omega)
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show (3^v-1)%3=2 by
      have h4 : 0<3^v := by positivity
      omega]
    decide
  have hc : Nat.Coprime A P := (h0.pow_left 2).pow_right _
  obtain ⟨V,_,hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc h1
  have h3 : A*V ≡ 1 [MOD P] := hi.trans (Nat.mod_eq_of_lt h1).symm
  let K := A*X%M+M*5
  have h4 : K ≡ A*X [MOD M] := by
    rw [Nat.ModEq,show K=A*X%M+M*5 from rfl,Nat.add_mul_mod_self_left,Nat.mod_mod]
  have h5 : 5*(3^v)^2≤3*K ∧ K<2*(3^v)^2 := by
    have h6 := Nat.mod_lt (A*X) (show 0<M by unfold M;positivity)
    unfold K
    omega
  have h6 : km v (V*K)=K := by
    have h7 := h3.mul_right K
    rw [one_mul,mul_assoc] at h7
    exact Eq.trans h7 (Nat.mod_eq_of_lt (lt_trans h5.2 h2))
  have h7 := (h3.of_dvd hm).mul_right X
  rw [mul_comm A V,mul_assoc,one_mul] at h7
  exact ⟨V*K,(h4.mul_left V).trans h7,by rw [h6];exact h5⟩

theorem fill_zeros {X m : ℕ} (hm : MirrorDigits m X) (hx : X<3^m) (n : ℕ) :
    MirrorDigits n X := by
  intro i _
  by_cases hi : i≤m
  · exact hm i hi
  have h : 3^m≤3^i := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := hm m le_rfl
  rw [Nat.mod_eq_of_lt hx] at h1
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hx h)]
  omega

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.prescribe_k
#print axioms HalfRuns.Inverse.fill_zeros
