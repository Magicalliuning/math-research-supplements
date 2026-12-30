import LiftEnds
import HighTarget
import LowSquare

namespace HalfRuns
namespace Tune
open Grow

/-- The location of the forced trit is internal even when both prescribed
ends are long. The hypotheses allow asymmetric target lengths. -/
theorem strong_ends {m z B : ℕ} (hz : 3 ∣ z) (hn : ¬9 ∣ z)
    (hi : Interior B (3^m)) (k N : ℕ) :
    ∃ h x y : ℕ, N≤h ∧ k+m+3≤h ∧ Strong h x y ∧
      x ≡ z [MOD 3^k] ∧ x^2/3^(210*h-m)=B := by
  obtain ⟨h,A,J,x,y,h1,_,w,hx,hl,hu⟩ := two_ends hz hn hi k (N+k+m+3)
  have h2 : y-x+2*x=y+x := by
    have hh := w.seed.big
    omega
  obtain ⟨r,s,g,hr,hh⟩ := lift_ends (by omega : 3≤h) w.seed h2.symm
  exact ⟨h,r,s,by omega,by omega,g,
    (hr.of_dvd (pow_dvd_pow 3 (by omega : k≤2*h))).trans hx,
    (hh m (by omega)).trans (high_part (by omega) hl hu)⟩

theorem strong_squares {m Z B : ℕ} (hz : Z%27=9)
    (hi : Interior B (3^m)) (k N : ℕ) :
    ∃ h x y : ℕ, N≤h ∧ k+m+3≤h ∧ Strong h x y ∧
      x^2 ≡ Z [MOD 3^k] ∧ x^2/3^(210*h-m)=B := by
  obtain ⟨z,h1,h2,h3⟩ := low_sqrt hz k
  obtain ⟨h,x,y,h4,h5,g,h6,h7⟩ := strong_ends h1 h2 hi k N
  exact ⟨h,x,y,h4,h5,g,(h6.pow 2).trans h3,h7⟩

theorem mirror_mod {U V n : ℕ} (h : U ≡ V [MOD 3^n]) (hv : MirrorDigits n V) :
    MirrorDigits n U := by
  intro i hi
  rw [show U%3^i=V%3^i from h.of_dvd (pow_dvd_pow 3 hi)]
  exact hv i hi

theorem site_mod {U V i : ℕ} (h : U ≡ V [MOD 3^(i+1)]) : U/3^i%3=V/3^i%3 := by
  exact same_trit (n:=i+1) h (by omega)

theorem mirror_nine (n : ℕ) : MirrorDigits n 9 := by
  intro i _
  by_cases hi : i≤2
  · interval_cases i <;> decide
  have h1 : 27≤3^i := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤i)
  rw [Nat.mod_eq_of_lt (by omega : 9<3^i)]
  omega

/-- A legal prefix and suffix with an internal failure, all in one full-order window. -/
theorem ends_legal {m Z B k : ℕ} (hz : Z%27=9) (hm : MirrorDigits k Z)
    (hi : Interior B (3^m)) (hb : MirrorDigits m B) (N : ℕ) :
    ∃ h x y : ℕ, N≤h ∧ k+m+3≤h ∧ Strong h x y ∧
      x^2 ≡ Z [MOD 3^k] ∧ MirrorDigits k (x^2) ∧
      x^2/3^(210*h-m)=B ∧ MirrorDigits m (x^2/3^(210*h-m)) ∧
      ∃ i : ℕ, k≤i ∧ i+m<210*h ∧ x^2/3^i%3=2 := by
  obtain ⟨h,x,y,h1,h2,g,h3,h4⟩ := strong_squares hz hi k N
  refine ⟨h,x,y,h1,h2,g,h3,mirror_mod h3 hm,h4,by rwa [h4],?_⟩
  rcases g.site with hs|hs
  · exact ⟨6*h-2,by omega,by omega,hs⟩
  · exact ⟨6*h-1,by omega,by omega,hs⟩

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.strong_ends
#print axioms HalfRuns.Tune.strong_squares
#print axioms HalfRuns.Tune.mirror_mod
#print axioms HalfRuns.Tune.site_mod
#print axioms HalfRuns.Tune.mirror_nine
#print axioms HalfRuns.Tune.ends_legal
