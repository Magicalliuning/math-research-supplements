import TerminalRule

namespace HalfRuns
namespace Terminal

/-- The second square in the b=1 shape gives a period-78 obstruction.
For T odd and M=1 mod 4, quadratic reciprocity moves Y modulo M
to a fixed numerator 79. -/
theorem seventy_nine {T y : ℕ} (ht : T%4=3) (hl : 27≤T)
    (hy : y^2 ≡ 10+3*T [MOD phi T]) : 0≤jacobiSym 79 ((10+3*T)%316) := by
  let N := 10+3*T
  let M := phi T
  have h0 : M%4=1 := by
    rw [show M=T^2+T+1 from rfl,Nat.add_mod,Nat.add_mod (T^2),Nat.pow_mod,ht]
  have ho : Odd N := by unfold N;exact ⟨(10+3*T)/2,by omega⟩
  have hs : 0≤jacobiSym N M := nonnegative hy
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four h0 ho] at hs
  have he : 9*M ≡ 79 [MOD N] := by
    have h1 : 9*M=79+N*(3*T-7) := by
      have hT : 7≤3*T := by omega
      rw [Nat.mul_sub_left_distrib,← Nat.add_sub_assoc (Nat.mul_le_mul_left N hT)]
      have h2 : 9*M+N*7=79+N*(3*T) := by unfold M N phi;ring
      omega
    rw [h1]
    exact Nat.add_mul_mod_self_left _ _ _
  have hh : 0≤jacobiSym (↑(9*M)) N := by
    rw [Nat.cast_mul,show ((9:ℕ):ℤ)=3^2 by decide,jacobiSym.mul_left,jacobiSym.pow_left]
    exact mul_nonneg (sq_nonneg _) hs
  rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he)] at hh
  norm_num only [Nat.cast_ofNat] at hh
  rw [jacobiSym.mod_right 79 ho] at hh
  exact hh

theorem odd_four {t : ℕ} (ht : t%2=1) : 3^t%4=3 := by
  rw [show t=2*(t/2)+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
  norm_num

theorem Record.fixed {t x y : ℕ} (hw : SFAWindow (3*t+1) x y)
    (ht : 3≤t) (ho : t%2=1) (f : Record t (x^2) 1) :
    0≤jacobiSym 79 ((10+3*3^t)%316) := by
  rcases f.residue with ⟨h,_⟩|⟨_,h⟩
  · omega
  have h1 := (ysq hw).trans (h.add_right 1)
  rw [show 9+3*3^t+1=10+3*3^t by omega] at h1
  exact seventy_nine (odd_four ho) (Nat.pow_le_pow_right (by decide : 0<3) ht) h1

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.seventy_nine
#print axioms HalfRuns.Terminal.odd_four
#print axioms HalfRuns.Terminal.Record.fixed
