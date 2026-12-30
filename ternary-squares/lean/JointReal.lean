import JointOpt
import SharpReal

namespace HalfRuns
namespace Joint
open Sharp Grow

/-- Prescribe any legal triple starting in 100 (low end), including both
branches of the joint optimum. The construction also fixes the next trit to 0. -/
theorem realize {t A B C : ℕ} (ht : 3≤t) (ha : Legal t A) (hb : Legal t B)
    (hc : Legal t C) (h9 : A%27=9) (N : ℕ) :
    ∃ h x y : ℕ, N≤h ∧ RealFace t h x y ∧
      x^2%3^(3*t)=A+3^t*B+(3^t)^2*C := by
  let Z := A+3^t*B+(3^t)^2*C
  have hz : Legal (3*t) Z := by
    have h := (ha.join hb).join hc
    rw [pow_add 3 t t,← pow_two] at h
    rw [show 3*t=t+t+t by omega]
    exact h
  have hZ : Z ≡ A [MOD 3^t] := by
    unfold Z
    rw [show A+3^t*B+(3^t)^2*C=A+3^t*(B+3^t*C) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have hl : Z%27=9 := (show Z%27=A%27 from hZ.of_dvd (pow_dvd_pow 3 ht)).trans h9
  obtain ⟨h,x,y,hn,hg,he⟩ := realize_face (hz.pad (Nat.le_succ _)).mirror hl N
  exact ⟨h,x,y,hn,hg,(show x^2%3^(3*t)=Z%3^(3*t) from
    he.of_dvd (pow_dvd_pow 3 (Nat.le_succ _))).trans (Nat.mod_eq_of_lt hz.fit)⟩

/-- For each admissible A, the exact quantitative lower bound is sharp
even in the presence of the two ordinary and two signed full orders. -/
theorem attained_real {t A : ℕ} (ht : 3≤t) (ha : Legal t A) (h9 : A%27=9) (N : ℕ) :
    ∃ h x y : ℕ, N≤h ∧ RealFace t h x y ∧
      x^2%3^t=A ∧ x^2%3^(3*t)=target t A ∧ score t (x^2)=limit t A := by
  obtain ⟨hz,ha',he⟩ := target_exact (by omega : 2≤t) ha
  have hZ : target t A ≡ A [MOD 3^t] := ha'.trans (Nat.mod_eq_of_lt ha.fit).symm
  have hl : target t A%27=9 :=
    (show target t A%27=A%27 from hZ.of_dvd (pow_dvd_pow 3 ht)).trans h9
  obtain ⟨h,x,y,hn,hg,hw⟩ := realize_face (hz.pad (Nat.le_succ _)).mirror hl N
  have hv := hw.of_dvd (pow_dvd_pow 3 (Nat.le_succ _))
  have hv' := hv.of_dvd (pow_dvd_pow 3 (by omega : t≤3*t))
  exact ⟨h,x,y,hn,hg,(show x^2%3^t=target t A%3^t from hv').trans ha',
    (show x^2%3^(3*t)=target t A%3^(3*t) from hv).trans (Nat.mod_eq_of_lt hz.fit),
    (score_equal hv).trans he⟩

end Joint
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Joint.realize
#print axioms HalfRuns.Joint.attained_real
