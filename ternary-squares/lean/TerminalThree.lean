import TerminalShape

namespace HalfRuns
namespace Terminal

theorem mod_thirteen (t : ℕ) :
    (t%3=0 ∧ 3^t%13=1) ∨ (t%3=1 ∧ 3^t%13=3) ∨ (t%3=2 ∧ 3^t%13=9) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;> rw [g] <;> omega

theorem mod_phi {T : ℕ} (h : T%13=3 ∨ T%13=9) : 13 ∣ phi T := by
  apply Nat.dvd_of_mod_eq_zero
  rw [phi,Nat.add_mod,Nat.add_mod (T^2),Nat.pow_mod]
  rcases h with h|h <;> rw [h]

theorem no_square {x : ℕ} : x^2%13≠2 ∧ x^2%13≠6 ∧ x^2%13≠11 := by
  have h := Nat.mod_lt x (by decide : 0<13)
  rw [Nat.pow_mod]
  interval_cases x%13 <;> decide

theorem phase {t x y b : ℕ} (hw : SFAWindow (3*t+1) x y)
    (f : Record t (x^2) b) : 3 ∣ t ∨ (t%3=2 ∧ b=0) := by
  rcases mod_thirteen t with ⟨ht,_⟩|⟨ht,hv⟩|⟨ht,hv⟩
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ht)
  · have hd := mod_phi (Or.inl hv)
    have hy := (ysq hw).of_dvd hd
    have hn := no_square (x:=y)
    rcases f.residue with ⟨_,h⟩|⟨_,h⟩
    · have h1 := hy.trans ((h.of_dvd hd).add_right 1)
      rw [Nat.ModEq,Nat.add_mod (3*(3^t)^2),Nat.mul_mod 3,Nat.pow_mod (3^t),hv] at h1
      omega
    · have h1 := hy.trans ((h.of_dvd hd).add_right 1)
      rw [Nat.ModEq,Nat.add_mod (9+3*3^t),Nat.add_mod 9,Nat.mul_mod 3,hv] at h1
      omega
  · rcases f.residue with ⟨hb,_⟩|⟨_,h⟩
    · exact Or.inr ⟨ht,hb⟩
    · have hd := mod_phi (Or.inr hv)
      have h1 := ((ysq hw).of_dvd hd).trans ((h.of_dvd hd).add_right 1)
      rw [Nat.ModEq,Nat.add_mod (9+3*3^t),Nat.add_mod 9,Nat.mul_mod 3,hv] at h1
      have hn := no_square (x:=y)
      omega

end Terminal
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Terminal.mod_thirteen
#print axioms HalfRuns.Terminal.mod_phi
#print axioms HalfRuns.Terminal.no_square
#print axioms HalfRuns.Terminal.phase
