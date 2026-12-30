import TunedEnds

namespace HalfRuns
namespace Tune
open Grow

theorem join_mod {C R : ℕ} (hC : C<R) (B S : ℕ) (hS : 0<S) :
    (C+R*B)%(R*S)=C+R*(B%S) := by
  have h1 : C+R*(B%S)<R*S := by
    have h2 := Nat.mul_le_mul_left R (show B%S+1≤S from Nat.mod_lt _ hS)
    rw [mul_add,mul_one] at h2
    omega
  have he : C+R*B=C+R*(B%S)+R*S*(B/S) := by
    linear_combination R*(Nat.mod_add_div B S).symm
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1]

theorem join_legal {m n B C : ℕ} (hB : MirrorDigits m B) (hC : MirrorDigits n C)
    (hc : C<3^n) : MirrorDigits (n+m) (C+3^n*B) := by
  have h1 := hC n le_rfl
  rw [Nat.mod_eq_of_lt hc] at h1
  intro i hi
  rcases le_or_gt i n with h|h
  · have he : C+3^n*B ≡ C [MOD 3^n] := Nat.add_mul_mod_self_left _ _ _
    rw [show (C+3^n*B)%3^i=C%3^i from he.of_dvd (pow_dvd_pow _ h)]
    exact hC i h
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h.le
    subst i
    rw [pow_add,join_mod hc _ _ (by positivity)]
    have hb := Nat.mul_le_mul_left (3^n) (show 2*(B%3^j)+1≤3^j from hB j (by omega))
    nlinarith only [h1,hb]

theorem in_1010 {m C : ℕ} (hc : C<3^m) : Interior (C+3^m*30) (3^(m+4)) := by
  rw [pow_add]
  constructor <;> omega

theorem legal_1010 : MirrorDigits 4 30 := by
  intro i hi
  interval_cases i <;> decide

/-- Arbitrary legal blocks at the two ends after a fixed marker at each end.
Big-endian notation for the prescribed words is 1010 C ... D 100.
The length may depend on C and D. -/
theorem free_ends {m k C D : ℕ} (hc : C<3^m) (hC : MirrorDigits m C)
    (hd : D<3^k) (hD : MirrorDigits k D) (N : ℕ) :
    ∃ h x y : ℕ, N≤h ∧ k+m+10≤h ∧ Strong h x y ∧
      x^2%3^(3+k)=9+27*D ∧ MirrorDigits (3+k) (x^2) ∧
      x^2/3^(210*h-(m+4))=C+3^m*30 ∧ MirrorDigits (m+4) (x^2/3^(210*h-(m+4))) ∧
      ∃ i : ℕ, 3+k≤i ∧ i+(m+4)<210*h ∧ x^2/3^i%3=2 := by
  have h1 := join_legal legal_1010 hC hc
  have h2 := join_legal hD (mirror_nine 3) (by decide)
  have h3 : (9+3^3*D)%27=9 := by omega
  obtain ⟨h,x,y,h4,h5,g,h6,h7,h8,h9,h10⟩ := ends_legal h3 h2 (in_1010 hc) h1 N
  refine ⟨h,x,y,h4,by omega,g,?_,h7,h8,h9,h10⟩
  change x^2%3^(3+k)=(9+27*D)%3^(3+k) at h6
  rw [h6,Nat.mod_eq_of_lt (by rw [pow_add];omega : 9+27*D<3^(3+k))]

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.join_mod
#print axioms HalfRuns.Tune.join_legal
#print axioms HalfRuns.Tune.in_1010
#print axioms HalfRuns.Tune.legal_1010
#print axioms HalfRuns.Tune.free_ends
