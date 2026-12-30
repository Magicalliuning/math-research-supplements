import FreeDigits

namespace HalfRuns
namespace Tune
open Grow

def AtSite (i X : ℕ) : Prop := MirrorDigits i X ∧ X/3^i%3=2

theorem marked {i V : ℕ} (h : V<3^i) (hv : MirrorDigits i V) :
    AtSite i (V+3^i*2) := by
  have hp : 0<3^i := by positivity
  have h1 : V+3^i*2 ≡ V [MOD 3^i] := Nat.add_mul_mod_self_left _ _ _
  refine ⟨mirror_mod h1 hv,?_⟩
  rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h]

theorem AtSite.pull {i X Z : ℕ} (hz : AtSite i Z) (h : X ≡ Z [MOD 3^(i+1)]) :
    AtSite i X := by
  exact ⟨mirror_mod (h.of_dvd (pow_dvd_pow 3 (by omega : i≤i+1))) hz.1,(site_mod h).trans hz.2⟩

theorem AtSite.first {i L X : ℕ} (hz : AtSite i X) (hi : 2≤i) (hl : i+1<L) :
    SFAFirst L X := ⟨i,hi,hl,hz.2,hz.1⟩

/-- Every index i≥3, not only multiples of three, occurs as the first
failure in unboundedly many true short-tail windows. -/
theorem delayed {i m C : ℕ} (hi : 3≤i) (hc : C<3^m) (N : ℕ) :
    ∃ h x y : ℕ, N≤h ∧ i+m+8≤h ∧ Strong h x y ∧ AtSite i (x^2) ∧
      x^2/3^(210*h-(m+4))=C+3^m*30 := by
  have h1 : 27≤3^i := Nat.pow_le_pow_right (by decide : 0<3) hi
  have h2 : 27 ∣ 3^i := pow_dvd_pow 3 hi
  have h3 : (9+3^i*2)%27=9 := by omega
  obtain ⟨h,x,y,h4,h5,g,h6,h7⟩ := strong_squares h3 (in_1010 hc) (i+1) N
  exact ⟨h,x,y,h4,by omega,g,(marked (by omega : 9<3^i) (mirror_nine i)).pull h6,h7⟩

theorem mirror_four (n : ℕ) : MirrorDigits n 4 := by
  intro i _
  by_cases hi : i≤1
  · interval_cases i <;> decide
  have h1 : 9≤3^i := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤i)
  rw [Nat.mod_eq_of_lt (by omega : 4<3^i)]
  omega

theorem sharp_local {t : ℕ} (ht : 3≤t) :
    AtSite (3*t) (9+3^t*4+3^(3*t)*2) := by
  have h1 : 27≤3^t := Nat.pow_le_pow_right (by decide : 0<3) ht
  have h2 := join_legal (mirror_four (2*t)) (mirror_nine t) (by omega)
  rw [show t+2*t=3*t by omega] at h2
  have h3 := Nat.pow_le_pow_right (by decide : 0<3) (show t+2≤3*t by omega)
  rw [pow_add] at h3
  exact marked (by omega) h2

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.marked
#print axioms HalfRuns.Tune.AtSite.pull
#print axioms HalfRuns.Tune.AtSite.first
#print axioms HalfRuns.Tune.delayed
#print axioms HalfRuns.Tune.mirror_four
#print axioms HalfRuns.Tune.sharp_local
