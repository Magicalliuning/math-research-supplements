import TerminalSeventy

namespace HalfRuns
namespace Terminal

/-- If the exponent quotient is -1 mod 3, the residue uses T^2.
Multiply the two conjugate linear forms before taking symbols. -/
theorem conjugate {T y : ℕ} (ht : T%4=3) (hl : 27≤T)
    (hy : y^2 ≡ 10+3*T^2 [MOD phi T]) :
    0≤jacobiSym 79 ((10+3*T)%316)*jacobiSym 79 (phi T%316) := by
  let N := 10+3*T
  let M := phi T
  let P := 10+3*T^2
  have h0 : M%4=1 := by
    rw [show M=T^2+T+1 from rfl,Nat.add_mod,Nat.add_mod (T^2),Nat.pow_mod,ht]
  have ho : Odd N := by unfold N;exact ⟨(10+3*T)/2,by omega⟩
  have ho' : Odd M := ⟨M/2,by omega⟩
  have hs : 0≤jacobiSym P M := nonnegative hy
  have he : 9*M ≡ 79 [MOD N] := by
    have h1 : 9*M=79+N*(3*T-7) := by
      have hT : 7≤3*T := by omega
      rw [Nat.mul_sub_left_distrib,← Nat.add_sub_assoc (Nat.mul_le_mul_left N hT)]
      have h2 : 9*M+N*7=79+N*(3*T) := by unfold M N phi;ring
      omega
    rw [h1]
    exact Nat.add_mul_mod_self_left _ _ _
  have he' : N*P ≡ 79 [MOD M] := by
    rw [show N*P=79+M*(9*T+21) by unfold N M P phi;ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have h1 : 0≤jacobiSym (↑(9*M)) N*jacobiSym (↑(N*P)) M := by
    rw [Nat.cast_mul,Nat.cast_mul,show ((9:ℕ):ℤ)=3^2 by decide,jacobiSym.mul_left,
      jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.quadratic_reciprocity_one_mod_four h0 ho]
    have h2 := mul_nonneg (sq_nonneg (jacobiSym 3 N)) (mul_nonneg (sq_nonneg (jacobiSym N M)) hs)
    linear_combination h2
  rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he),
    jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he')] at h1
  norm_num only [Nat.cast_ofNat] at h1
  rw [jacobiSym.mod_right 79 ho,jacobiSym.mod_right 79 ho'] at h1
  exact h1

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.conjugate
