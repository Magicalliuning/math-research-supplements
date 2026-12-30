import TernaryWindow
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace HalfRuns
namespace Sharp

theorem nine_mod {t : ℕ} (ht : 0<t) (he : 2 ∣ t) : 3^t%24=9 := by
  obtain ⟨u,hu⟩ := he
  subst t
  have hu : 0<u := by omega
  rw [pow_mul]
  change 9^u%24=9
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases hz : u=0
    · subst u;decide
    rw [pow_succ,Nat.mul_mod,ih (by omega) (by omega)]

theorem no_square_mod_eight {d : ℕ} :
    ¬((8:ℤ) ∣ (d:ℤ)^2-3 ∨ (8:ℤ) ∣ (d:ℤ)^2+3) := by
  have h1 : d^2%8=0 ∨ d^2%8=1 ∨ d^2%8=4 := by
    have hh := Nat.mod_lt d (by decide : 0<8)
    rw [Nat.pow_mod]
    interval_cases d%8 <;> decide
  have h2 : (d:ℤ)^2=((d^2:ℕ):ℤ) := by push_cast; rfl
  rw [h2]
  omega

theorem no_square_five_twelve {d M : ℕ} (hm : M%12=5) :
    ¬ ((M:ℤ) ∣ (d:ℤ)^2-3 ∨ (M:ℤ) ∣ (d:ℤ)^2+3) := by
  have ho : Odd M := ⟨M/2,by omega⟩
  have hj : jacobiSym 3 M= -1 := by
    rw [jacobiSym.mod_right 3 ho]
    change jacobiSym 3 (M%12)= -1
    rw [hm]
    norm_num
  have hj' : jacobiSym (-3) M= -1 := by
    rw [jacobiSym.mod_right (-3) ho]
    change jacobiSym (-3) (M%12)= -1
    rw [hm]
    norm_num
  have hs : 0≤jacobiSym ((d:ℤ)^2) M := by
    rw [jacobiSym.pow_left]
    exact sq_nonneg _
  intro h
  rcases h with h|h
  · have he : (3:ℤ) ≡ (d:ℤ)^2 [ZMOD M] := Int.modEq_iff_dvd.mpr h
    rw [jacobiSym.mod_left' (b:=M) he] at hj
    omega
  · have he : (-3:ℤ) ≡ (d:ℤ)^2 [ZMOD M] :=
      Int.modEq_iff_dvd.mpr (by rwa [sub_neg_eq_add])
    rw [jacobiSym.mod_left' (b:=M) he] at hj'
    omega

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.nine_mod
#print axioms HalfRuns.Sharp.no_square_mod_eight
#print axioms HalfRuns.Sharp.no_square_five_twelve
